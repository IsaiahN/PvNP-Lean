/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_82
  (top-pair residual attempt — `InterpTop80`/`TopSelector80`):

  Mint81 discharged the per-pair positioning application
  (`perPair_positioned81`/`_degree81`/`_canonical81`) and REFUTED the
  uniform per-pair cap `HiCap81` at weight `n` (Mint79 good coin +
  Mint78 `weight_in_window78`): no window with `k + r ≤ n` contains
  weight `n`.  The residual Mint80 named was `InterpTop80`
  (interpolator at `k + r ≤ n + 1`) / `TopSelector80`
  (degree-budgeted selector for the `w = n` path).

  This mint takes route (a) — an explicit top-boundary selector
  handling — and discharges it, and isolates the one genuinely
  remaining step as the named field `OffTopCap82`:

  * THE TOP SELECTOR (DISCHARGED, `topSelector82`): at weight `n`
    with `j ≤ n`, `thrBit j x = 1` identically, so the constant-`1`
    gate `⟨{∅}⟩` (degree `0 ≤ Dfun n ε`) reads it on every good
    coin — this is `Mint80.TopSelector80` discharged
    (`Mint80.TopSelector80` itself).  The dual `w = 0` selector
    (`bottomSelector82`): at weight `0`, `thrBit j x = 1` iff
    `j = 0`, read by the `j`-dependent constant gate
    (`j = 0 ↦ ⟨{∅}⟩`, else `⟨∅⟩`), again degree `0`.
  * THE DUAL WINDOW SPLIT (DISCHARGED): the bottom window `(0, 1)`
    contains weight `0` and satisfies `0 + 1 ≤ n` for `n ≥ 1`
    (on-interface), while the top window `(n, 1)` contains weight
    `n` with `n + 1 ≤ n + 1` but lies off-interface (`n + 1 ≰ n`).
    So the two sides genuinely differ: the `w = 0` end needs no
    selector; the `w = n` end needs the `+1` step isolated.
  * DEGREE THREADING (DISCHARGED): the top/bottom gates have
    degree `0 ≤ Dfun n ε`; composed with the Mint74 selector band
    the composed degree is `≤ 2D + 0 = 2D` (Mint78
    `composed_degree78` / Mint57 `nearCompDegree57`), the Mint48
    interpolator is unconditional (`Mint48.interpEngine`), and
    Mint57's closed form / threading induction carry the budget
    (`degree_closed_form57`, `recursive_of_core57`).
  * THE NAMED SUB-FIELD `OffTopCap82` (NOT discharged): the
    sampled-window top `Hi ≤ n` on every good canonical pair with
    `weight x < n`.  With the top selector in hand, this is exactly
    the remaining step of the couple-bound impossibility for the
    x-split (`splitFull82`: top pair by the constant gate, off-top
    pair by Mint81 `perPair_canonical81` under this cap).  The
    uniform replacement remains refuted: Mint80's couple bound
    (`sizing80_lower`, `excludingTop80_lower`, `productCoin80_lower80`)
    blocks every per-coin window under the sharp budget.
  * THE REDUCTIONS (DISCHARGED): `PairTopCoin82 Dfun`
    (`ProductCoin77` + `OffTopCap82`) implies `ProductCoin77 →
    ProductCoin76 → OneStep72` by application.  No endpoint claim:
    `OffTopCap82` is not discharged, and `HiCap81` is refuted.

  Verdict: PARTIAL with named sub-field `OffTopCap82`; the
  top/bottom selector handling, dual window split, degree/error
  threading, Mint48/Mint57 threading and all chain reductions are
  discharged.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint81

open Filter Classical

namespace FrontierB3bMint

namespace Mint82

/-! ## The top selector, discharged by the constant-1 gate -/

/-- DISCHARGED (`Mint80.TopSelector80`): the constant-`1` gate
`⟨{∅}⟩` has degree `0 ≤ Dfun n ε` and reads `thrBit = 1` at
weight `n` for `j ≤ n`. -/
theorem topSelector82 {Dfun : Nat → ℝ → Nat} : Mint80.TopSelector80 Dfun := by
  intro n ε _hn _hε0 _hε4
  refine ⟨fun _ _ => ⟨{∅}⟩, fun _ _ => ?_, ?_⟩
  · intro s hs
    have hs' : s = ∅ := Finset.mem_singleton.mp hs
    subst hs'
    simp
  · intro j hj x hw r _hgood
    have hthr : Mint43.thrBit j x = 1 := by
      unfold Mint43.thrBit
      split_ifs with h
      · rfl
      · exfalso; omega
    have hev : (⟨{∅}⟩ : PolyF2Gate (Fin n × Fin 2)).eval (oneHotVec x) = 1 := by
      simp [PolyF2Gate.eval]
    rw [hev, hthr]

/-- The top gate reads `thrBit` at weight `n` (the per-pair form). -/
theorem topReads82 {n j : Nat} (hj : j ≤ n) (x : Fin n → Bool)
    (hw : Mint43.weight x = n) :
    (⟨{∅}⟩ : PolyF2Gate (Fin n × Fin 2)).eval (oneHotVec x) = Mint43.thrBit j x := by
  have hthr : Mint43.thrBit j x = 1 := by
    unfold Mint43.thrBit
    split_ifs with h
    · rfl
    · exfalso; omega
  have hev : (⟨{∅}⟩ : PolyF2Gate (Fin n × Fin 2)).eval (oneHotVec x) = 1 := by
    simp [PolyF2Gate.eval]
  rw [hev, hthr]

/-! ## The dual bottom selector, discharged -/

/-- The dual `w = 0` selector field (the bottom end needs a
`j`-dependent constant: `thrBit j x = 1` iff `j = 0` at weight `0`). -/
def BottomSelector82 (Dfun : Nat → ℝ → Nat) : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (H : Fin (n ^ (Mint57.ceilDiv10 n)) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (H r j).DegreeBound (Dfun n ε)) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool), Mint43.weight x = 0 →
        ∀ r : Fin (n ^ (Mint57.ceilDiv10 n)),
          ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
          (H r j).eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED: the bottom selector by the `j`-dependent constant
gate (`j = 0 ↦ ⟨{∅}⟩`, else `⟨∅⟩`), degree `0`. -/
theorem bottomSelector82 {Dfun : Nat → ℝ → Nat} : BottomSelector82 Dfun := by
  intro n ε _hn _hε0 _hε4
  refine ⟨fun _ j => if j = 0 then ⟨{∅}⟩ else ⟨∅⟩, fun r j => ?_, ?_⟩
  · intro s hs
    by_cases hj : j = 0
    · subst hj
      have hs' : s = ∅ := Finset.mem_singleton.mp hs
      subst hs'
      simp
    · have hs2 : s ∈ (∅ : Finset (Finset (Fin n × Fin 2))) := by
        simp only [ite_eq_right hj] at hs
        exact hs
      exact absurd hs2 (Finset.notMem_empty s)
  · intro j hj x hw r _hgood
    by_cases h0 : j = 0
    · have hthr : Mint43.thrBit j x = 1 := by
        unfold Mint43.thrBit
        split_ifs with h
        · rfl
        · exfalso; omega
      have hev : (if j = 0 then (⟨{∅}⟩ : PolyF2Gate (Fin n × Fin 2))
          else ⟨∅⟩).eval (oneHotVec x) = 1 := by
        rw [ite_eq_left h0]; simp [PolyF2Gate.eval]
      rw [hev, hthr]
    · have hthr : Mint43.thrBit j x = 0 := by
        unfold Mint43.thrBit
        split_ifs with h
        · exfalso; omega
        · rfl
      have hev : (if j = 0 then (⟨{∅}⟩ : PolyF2Gate (Fin n × Fin 2))
          else ⟨∅⟩).eval (oneHotVec x) = 0 := by
        rw [ite_eq_right h0]; simp [PolyF2Gate.eval]
      rw [hev, hthr]

/-- The combined top-pair selector (top + bottom), DISCHARGED. -/
def TopPairSelector82 (Dfun : Nat → ℝ → Nat) : Prop :=
  Mint80.TopSelector80 Dfun ∧ BottomSelector82 Dfun

/-- DISCHARGED: `TopPairSelector82` from the two selectors. -/
theorem topPairSelector82 {Dfun : Nat → ℝ → Nat} : TopPairSelector82 Dfun :=
  ⟨topSelector82, bottomSelector82⟩

/-! ## The dual window split -/

/-- DISCHARGED: the top window `(n, 1)` admits weight `n` with
`k + r = n + 1` (Mint80, by application). -/
theorem topWindow82 {n : Nat} :
    ∃ (k r : Nat), 0 < r ∧ k + r = n + 1 ∧
      Mint78.WindowContains78 ((fun _ => true) : Fin n → Bool) k r := by
  obtain ⟨k, r, hr0, hkr, hcont⟩ := Mint80.top_window_admits80 (n := n)
  have hkr' : k + r = n + 1 := by
    obtain ⟨i, hi⟩ := hcont
    rw [Mint79.weight_all_true79] at hi
    have hlt := i.isLt
    omega
  exact ⟨k, r, hr0, hkr', hcont⟩

/-- DISCHARGED: the top window is off-interface — `n + 1 ≤ n` is false. -/
theorem topOutside82 {n : Nat} : ¬ (n + 1 ≤ n) :=
  Mint80.top_window_outside_interp80

/-- DISCHARGED: the bottom window `(0, 1)` contains weight `0` and is
on-interface (`0 + 1 ≤ n` for `n ≥ 1`). -/
theorem bottomWindow82 {n : Nat} (hn : 1 ≤ n) :
    ∃ (k r : Nat), 0 < r ∧ k + r ≤ n ∧
      Mint78.WindowContains78 ((fun _ => false) : Fin n → Bool) k r := by
  refine ⟨0, 1, by omega, by omega, ⟨⟨0, by omega⟩, by simp [Mint80.weight_all_false80]⟩⟩

/-! ## Degree threading through Mint48 + Mint57 -/

/-- DISCHARGED: the Mint48 interpolator engine, unconditional
(`Mint48.interpEngine`). -/
theorem interpEngine82 : Mint46.AW15_InterpEngine :=
  Mint48.interpEngine

/-- DISCHARGED: the top/bottom gates have degree `0 ≤ Dfun n ε`. -/
theorem selectorDegree82 {n : Nat} {D : Nat} (G : PolyF2Gate (Fin n × Fin 2))
    (hG : G = ⟨{∅}⟩ ∨ G = ⟨∅⟩) : G.DegreeBound D := by
  rcases hG with rfl | rfl
  · intro s hs
    have hs' : s = ∅ := Finset.mem_singleton.mp hs
    subst hs'
    simp
  · intro s hs
    exact absurd hs (Finset.notMem_empty s)

/-- DISCHARGED (composed degree): the top gate (`degree 0`) through
the Mint74 selector band — composed degree `≤ 2D + 0`, Mint78
`composed_degree78` by application. -/
theorem composedTopDegree82 {n : Nat} {A B : PolyF2Gate (Fin n × Fin 2)} {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) :
    (Mint74.ComposedGate74 A B ⟨{∅}⟩).DegreeBound (2 * D + 0) := by
  have hG : (⟨{∅}⟩ : PolyF2Gate (Fin n × Fin 2)).DegreeBound 0 := by
    intro s hs
    have hs' : s = ∅ := Finset.mem_singleton.mp hs
    subst hs'
    simp
  exact Mint78.composed_degree78 hA hB hG

/-- DISCHARGED (Mint57 one-step degree): the NEAR selector composed
with the top gate (`degree 0`) has degree `≤ 2D`
(`Mint57.nearCompDegree57`, by application). -/
theorem nearCompTopDegree82 {ι : Type*} [DecidableEq ι]
    {A B : PolyF2Gate ι} {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) :
    (Mint27.gateMul (Mint46.nearGate A B) (⟨{∅}⟩ : PolyF2Gate ι)).DegreeBound
      (2 * D + 0) := by
  have hG : (⟨{∅}⟩ : PolyF2Gate ι).DegreeBound 0 := by
    intro s hs
    have hs' : s = ∅ := Finset.mem_singleton.mp hs
    subst hs'
    simp
  simpa using Mint57.nearCompDegree57 hA hB hG

/-- DISCHARGED: Mint57's degree closed form (the `Dfun` budget),
by application. -/
theorem degreeClosed82 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint57.degree_closed_form57 Dfun C hC hrec hbase n ε hε0 hε4

/-- DISCHARGED: Mint57's threading induction — recursion from the
core (by application). -/
theorem recursiveOfCore82 (h : Mint57.AW15_AssemblyThreading_core) :
    Mint46.AW15_RecursiveConstruction :=
  Mint57.recursive_of_core57 h

/-- DISCHARGED: error accounting unchanged (Mint78, by application). -/
theorem error82 {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 :=
  Mint78.band_error78 hε0 hε4

/-! ## The named sub-field -/

/-- NAMED SUB-FIELD `OffTopCap82` (NOT discharged): the
sampled-window top satisfies `Hi ≤ n` on every good canonical pair
with `weight x < n`.  With the top selector discharged above, this
cap is exactly the remaining step for the x-split closeout: top
pairs (`w = n`) are read by the constant gate, off-top pairs by
Mint81's per-pair positioned window under this cap.  The uniform
all-weights cap `HiCap81` is refuted (Mint81); the same-coin
uniform window remains blocked by Mint80's couple bound. -/
def OffTopCap82 : Prop :=
  ∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool), Mint43.weight x < n →
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
    ∀ (r : Fin (n ^ (Mint57.ceilDiv10 n))),
      ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
      ((Mint46.sampleWeight x (Mint77.canonicalOf77 n r) : ℝ) /
          ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
        (n : ℝ)

/-- REFUTED (Mint81, by application): the uniform cap over ALL
weights is impossible — at the all-true input some coin is good and
`n = weight < Hi`. -/
theorem hiCapRefuted82 : ¬ Mint81.HiCap81 :=
  Mint81.hiCap_refuted81

/-- DISCHARGED (the x-split, conditional on `OffTopCap82`): top
pairs are read by the constant-`1` gate, off-top pairs by Mint81's
per-pair positioned window under the cap — with the selector-band
inputs (`A = 0, B = 1`) the composed gate reads `thrBit`. -/
theorem splitFull82 (hcap : OffTopCap82) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (n ^ (Mint57.ceilDiv10 n)))
    (hgood : ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))
    (j : Nat) (hj : j ≤ n) (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ H : PolyF2Gate (Fin n × Fin 2), H.eval (oneHotVec x) = Mint43.thrBit j x := by
  by_cases htop : Mint43.weight x = n
  · exact ⟨⟨{∅}⟩, topReads82 hj x htop⟩
  · have hlt : Mint43.weight x < n :=
      Nat.lt_of_le_of_ne (Mint78.weight_le78 x) htop
    have hHi := hcap n hn x hlt ε hε0 hε4 r hgood
    obtain ⟨G, _k, _r', _hr0, _hkr, _hdeg, _hrw, heval⟩ :=
      Mint81.perPair_canonical81 n hn x ε r hgood hHi j A B hA hB
    exact ⟨Mint74.ComposedGate74 A B G, heval⟩

/-- DISCHARGED (the x-split, degree form): under `2δn + 2 ≤ D`
the off-top branch is `perPair_positioned_degree81` (Mint81, by
application); the top branch is the degree-`0` constant gate. -/
theorem splitFullDegree82 (hcap : OffTopCap82) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (n ^ (Mint57.ceilDiv10 n)))
    (hgood : ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))
    (j : Nat) (hj : j ≤ n) (A B : PolyF2Gate (Fin n × Fin 2))
    {D : Nat} (hD : 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ≤ (D : ℝ))
    (hAdeg : A.DegreeBound D) (hBdeg : B.DegreeBound D)
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ H : PolyF2Gate (Fin n × Fin 2),
      H.DegreeBound (2 * D + D) ∧ H.eval (oneHotVec x) = Mint43.thrBit j x := by
  by_cases htop : Mint43.weight x = n
  · refine ⟨⟨{∅}⟩, ?_, topReads82 hj x htop⟩
    intro s hs
    have hs' : s = ∅ := Finset.mem_singleton.mp hs
    subst hs'
    simp
  · have hlt : Mint43.weight x < n :=
      Nat.lt_of_le_of_ne (Mint78.weight_le78 x) htop
    have hHi := hcap n hn x hlt ε hε0 hε4 r hgood
    obtain ⟨G, _k, _r', _hr0, _hkr, hrD, _hGdegD, hcomp, heval⟩ :=
      Mint81.perPair_positioned_degree81 n hn x ε
        (Mint77.canonicalOf77 n r) hgood hHi j A B hD hAdeg hBdeg hA hB
    refine ⟨Mint74.ComposedGate74 A B G, ?_, heval⟩
    intro s hs
    have h := hcomp s hs
    omega

/-! ## The couple bound blocks the uniform replacement (Mint80) -/

/-- DISCHARGED: under `SharpWindowSizing80`, containing weight `0`
forces `kOf = 0` and containing weight `n` forces `rOf ≥ n + 1`
— hence `Dfun n ε ≥ n + 1` (Mint80, by application). -/
theorem coupleTop82 {Dfun : Nat → ℝ → Nat} (hS : Mint80.SharpWindowSizing80 Dfun)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    n + 1 ≤ Dfun n ε :=
  Mint80.sizing80_lower hS n ε hn hε0 hε4

/-- DISCHARGED: under `SharpWindowExcludingTop80`, the couple
`(weight 0, weight n − 1)` forces `rOf ≥ n`
— hence `Dfun n ε ≥ n` (Mint80, by application). -/
theorem coupleExcl82 {Dfun : Nat → ℝ → Nat}
    (hS : Mint80.SharpWindowExcludingTop80 Dfun) (n : Nat) (ε : ℝ)
    (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    n ≤ Dfun n ε :=
  Mint80.excludingTop80_lower hS n ε hn hε0 hε4

/-- REFUTED (Mint80, by application): the assembled `n + 1` coin
`ProductCoin80` is contradictory under the sharp budget. -/
theorem productCoin80Refuted82 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hB : Mint80.SharpBudget80 Dfun C) : ¬ Mint80.ProductCoin80 Dfun :=
  Mint80.productCoin80_refuted_of_budget80 hB

/-- REFUTED (Mint80, by application): `ExcludingTop80` is
contradictory under the sharp budget. -/
theorem excludingTopRefuted82 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hB : Mint80.SharpBudget80 Dfun C) : ¬ Mint80.ExcludingTop80 Dfun :=
  Mint80.excludingTop80_refuted_of_budget80 hB

/-! ## The coin with the off-top cap, and the chain -/

/-- The coin with the top-pair split `PairTopCoin82 Dfun`: the
same gates/data as `ProductCoin77` plus the off-top cap
`OffTopCap82` (Note: `OffTopCap82` is NOT discharged, so this
conjunction differs from Mint81's `PairCoin81` exactly in dropping
the weight-`n` pairs — which the top selector now covers). -/
def PairTopCoin82 (Dfun : Nat → ℝ → Nat) : Prop :=
  Mint77.ProductCoin77 Dfun ∧ OffTopCap82

/-- DISCHARGED (reduction): `PairTopCoin82 → ProductCoin77`. -/
theorem productCoin77_of_pairTopCoin82 {Dfun : Nat → ℝ → Nat}
    (hP : PairTopCoin82 Dfun) : Mint77.ProductCoin77 Dfun := hP.1

/-- DISCHARGED (reduction): `PairTopCoin82 → ProductCoin76`
(Mint77/Mint81 by application). -/
theorem productCoin76_of_pairTopCoin82 {Dfun : Nat → ℝ → Nat}
    (hP : PairTopCoin82 Dfun) : Mint76.ProductCoin76 Dfun :=
  Mint77.productCoin76_of_productCoin77 hP.1

/-- DISCHARGED (reduction): `PairTopCoin82 → OneStep72`
(Mint77/Mint81 by application). -/
theorem onestep72_of_pairTopCoin82 {Dfun : Nat → ℝ → Nat}
    (hP : PairTopCoin82 Dfun) : Mint72.OneStep72 Dfun :=
  Mint77.onestep72_of_productCoin77 hP.1

/-- DISCHARGED: with `ProductCoin77`, the off-top per-pair window
stands alongside the uniform `G` family (Mint81 by application) —
the top pair is dispatched by the constant gate instead. -/
theorem offTop_of_productCoin77 {Dfun : Nat → ℝ → Nat}
    (hP : Mint77.ProductCoin77 Dfun) (n : Nat) (hn : 10 ≤ n) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (j : Nat) (hj : j ≤ n) (x : Fin n → Bool)
    (r : Fin (n ^ (Mint57.ceilDiv10 n)))
    (hgood : ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r))
    (hHi : ((Mint46.sampleWeight x (Mint77.canonicalOf77 n r) : ℝ) /
        ((Mint57.ceilDiv10 n : Nat) : ℝ) +
        (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
      (n : ℝ)) :
    ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop) (_ : DecidablePred Bset),
      ∃ (k r' : Nat), 0 < r' ∧ k + r' ≤ n ∧
        Mint78.WindowContains78 x k r' ∧
        (r' : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ∧
        (Bset r →
          ∃ (H : PolyF2Gate (Fin n × Fin 2)),
            H.eval (oneHotVec x) = Mint43.thrBit j x) :=
  Mint81.perPair_of_productCoin77 hP n hn ε hε0 hε4 j hj x r hgood hHi

/-- DISCHARGED (reduction): sharp form from `PairTopCoin82`
(Mint77 by application). -/
theorem sharp82_of_pairTopCoin82 {Dfun : Nat → ℝ → Nat} {C : ℝ}
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbasefam : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))
    (hprod : PairTopCoin82 Dfun) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint77.sharp77_of_productCoin77 hC hrec hbase hbasefam hprod.1

/-- Verdict record for Mint82 (content-carrying): the top/bottom
selector discharge, the dual window split, the degree/error
threading, the couple-bound refutations and the discharged chain
reductions hold independently of the named field `OffTopCap82`;
the x-split itself holds conditionally on it. -/
theorem mint82_verdict :
    (∀ (Dfun : Nat → ℝ → Nat), Mint80.TopSelector80 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), BottomSelector82 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), TopPairSelector82 Dfun) ∧
    (∃ (k r : Nat), 0 < r ∧ k + r = 10 + 1 ∧
      Mint78.WindowContains78 ((fun _ => true) : Fin 10 → Bool) k r) ∧
    (∃ (k r : Nat), 0 < r ∧ k + r ≤ 10 ∧
      Mint78.WindowContains78 ((fun _ => false) : Fin 10 → Bool) k r) ∧
    ¬ Mint81.HiCap81 ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint80.SharpWindowSizing80 Dfun →
      ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
        n + 1 ≤ Dfun n ε) ∧
    (∀ (Dfun : Nat → ℝ → Nat) (C : ℝ), Mint80.SharpBudget80 Dfun C →
      ¬ Mint80.ProductCoin80 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), PairTopCoin82 Dfun → Mint77.ProductCoin77 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), PairTopCoin82 Dfun → Mint76.ProductCoin76 Dfun) ∧
    (∀ (Dfun : Nat → ℝ → Nat), PairTopCoin82 Dfun → Mint72.OneStep72 Dfun) ∧
    (OffTopCap82 → ∀ (n : Nat), 10 ≤ n →
      ∀ (x : Fin n → Bool), Mint43.weight x < n → ∀ (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (n ^ (Mint57.ceilDiv10 n))),
        ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r) →
        ((Mint46.sampleWeight x (Mint77.canonicalOf77 n r) : ℝ) /
            ((Mint57.ceilDiv10 n : Nat) : ℝ) +
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ) ≤
          (n : ℝ)) :=
  ⟨fun _ => topSelector82,
   fun _ => bottomSelector82,
   fun _ => topPairSelector82,
   topWindow82 (n := 10),
   bottomWindow82 (n := 10) (by norm_num),
   hiCapRefuted82,
   fun _ hS _ _ hn h0 h4 => coupleTop82 hS _ _ hn h0 h4,
   fun _ _ hB => productCoin80Refuted82 hB,
   fun _ h => productCoin77_of_pairTopCoin82 h,
   fun _ h => productCoin76_of_pairTopCoin82 h,
   fun _ h => onestep72_of_pairTopCoin82 h,
   fun h => fun n' hn' x' hlt' ε' h0' h4' r' hg' =>
     h n' hn' x' hlt' ε' h0' h4' r' hg'⟩

#print axioms topSelector82
#print axioms bottomSelector82
#print axioms topPairSelector82
#print axioms topWindow82
#print axioms bottomWindow82
#print axioms interpEngine82
#print axioms degreeClosed82
#print axioms recursiveOfCore82
#print axioms error82
#print axioms hiCapRefuted82
#print axioms splitFull82
#print axioms splitFullDegree82
#print axioms coupleTop82
#print axioms productCoin80Refuted82
#print axioms productCoin77_of_pairTopCoin82
#print axioms productCoin76_of_pairTopCoin82
#print axioms onestep72_of_pairTopCoin82
#print axioms offTop_of_productCoin77
#print axioms sharp82_of_pairTopCoin82
#print axioms mint82_verdict

end Mint82

end FrontierB3bMint
