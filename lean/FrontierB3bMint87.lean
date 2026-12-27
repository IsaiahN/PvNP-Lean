/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_87
  (`HalfSelect86` attempt — the preset per-coin choice, the last
  AW-side selector alignment step):

  Mint86 discharged everything around the preset:
  the explicit x-dependent rule (`halfChoice86`: the midpoint bit
  `halfBit86 = [mid ≤ weight x]` selects the containing half),
  the full-cube selector gate of degree `≤ n` (`halfSelectorGate86`,
  Mint70 interpolation), both panel orientations (Mint78/Mint74),
  the per-level degree/error accounting (`ε/2 + ε/8 = 5ε/8 ≤ ε`,
  Mint85 `bsetError85`), and the conditional reading through
  Mint85 (`halfSelectRead86`).  What Mint86 named as the minimal
  remaining step is `HalfSelect86`: a PRESET per-coin choice
  `(kOf, rOf)` (chosen from the coin/sample alone, before `x`)
  whose half contains `x` on `≥ 1 − ε/8` of the `Bset` coins per
  `x` — i.e. the preset aligns with the x-dependent bit
  `halfBit86` on almost every coin, for every `x` at once.

  This mint REFUTES `HalfSelect86` as stated, by the same
  vacuous-band instance Mint84 used against `HalvingStep83`
  (`n = 10`, `ε = 1 / exp 10`, `δ = √10 > 1`: every pair good,
  `Mint84.band_vacuous84`):

  * THE REFUTATION (DISCHARGED, `halfSelect87_refuted`): at that
    instance the per-`x` bad fraction `≤ ε/8 < 1/32` means each
    `Bset` covers `> 31/32` of the coins.  For the all-false
    input (weight `0`) and the all-true input (weight `10`),
    the two `Bset`s therefore SHARE a coin `r` (Mint85
    `bsetUnion85`: the conjunction's bad fraction is
    `≤ ε/8 + ε/8 = ε/4 < 1/16 < 1`, so the conjunction is
    nonempty).  At that shared, good coin the single preset
    window `[kOf r, kOf r + rOf r)` (length `≤ 6`,
    on-interface) would have to contain both weight `0` and
    weight `10` — impossible (`kOf r + j.val ≤ 9 < 10`).
  * WHY NO PRESET (canonical cover, Mint77 `canonicalOf`
    construction, averaging/union bound — all closed off): the
    alignment failure is not a matter of choosing the preset
    badly.  For every preset, the two extreme inputs force a
    shared good coin by pigeonhole; the `Bset` escape hatch
    cannot separate them because its bad budget `≤ ε/8`
    leaves `> 15/16` of coins shared.  No coin-alone rule —
    canonical cover, `canonicalOf77`-based, or averaged —
    can align the preset half with the x-dependent choice
    bit on `≥ 1 − ε/8` of the coins for all `x` at once:
    `halfBit86` genuinely flips between `x = ⊥ⁿ` and `x = ⊤ⁿ`
    on shared good coins, and one preset window cannot serve
    both.
  * DISCHARGED AROUND IT (by application of Mint86/Mint85):
    the explicit rule, the selector gate, both panel
    orientations, the degree/error accounting, the
    `HalfSelect86 ↔ SampleHalfSelect85` identity, and the
    conditional reading (`halfSelectRead86` — now vacuous,
    its premise being false).  Corollary: `SampleHalfSelect85`
    is refuted too (`sampleHalfSelect87_refuted`), via the
    Mint86 identity, so the halving route's last AW-side
    selector step is closed off, not merely open.

  Verdict: REFUTED for `HalfSelect86` as stated (and hence
  for `SampleHalfSelect85`).  `InterpOvershoot83` remains a
  named residual elsewhere; nothing here touches it.  No
  P=NP / P!=NP claim.
-/
import FrontierB3bMint86

open Filter Classical

namespace FrontierB3bMint

namespace Mint87

/-! ## The refutation of the preset-alignment step -/

/-- REFUTED: `HalfSelect86` (Mint86) is false as stated.
At `n = 10`, `ε = 1 / exp 10` the band is vacuous (Mint84
`band_vacuous84`), so every coin is good for every `x`.
The per-`x` `Bset` of the all-false input covers
`> 31/32` of the coins, and so does that of the all-true
input (bad fraction `≤ ε/8 < 1/32`); by Mint85's union bound
their conjunction is nonempty (bad fraction
`≤ ε/8 + ε/8 < 1`), so some coin `r` is good and in both
`Bset`s.  There the preset window of length `≤ (10+2)/2 = 6`,
on-interface, would need to contain both weight `0` and
weight `10` — but `kOf r + j.val ≤ 9 < 10`.  The `Bset`
escape hatch is too small to separate the extremes. -/
theorem halfSelect87_refuted : ¬ Mint86.HalfSelect86 := by
  intro h
  obtain ⟨kOf, rOf, _hpos, hon, hhalf, _SelOf, _hdeg, _hval, hper⟩ :=
    h 10 (1 / Real.exp 10) (by norm_num) Mint83.eps0_pos83 Mint83.eps0_lt83
  obtain ⟨BF, hBFd, hBFbad, hBFin⟩ := hper (fun _ => false)
  obtain ⟨BT, hBTd, hBTbad, hBTin⟩ := hper (fun _ => true)
  have hNpos : 0 < 10 ^ Mint57.ceilDiv10 10 := pow_pos (by norm_num) _
  have hub := @Mint85.bsetUnion85 _ hNpos BF BT hBFd hBTd
  have hNne : ((10 ^ Mint57.ceilDiv10 10 : Nat) : ℝ) ≠ 0 := by
    exact_mod_cast hNpos.ne'
  have hε : (1 : ℝ) / Real.exp 10 < 1 / 4 := Mint83.eps0_lt83
  have hub := Mint85.bsetUnion85 hNpos BF BT
  have h1 : (1 : ℝ) / Real.exp 10 / 8 < (1 / 4) / 8 :=
    div_lt_div_of_pos_right hε (by norm_num)
  have hsum := add_le_add hBFbad hBTbad
  obtain ⟨r, hBFr, hBTr⟩ : ∃ r, BF r ∧ BT r := by
    by_contra hcon
    have hf : Finset.univ.filter (fun r => ¬(BF r ∧ BT r)) = Finset.univ :=
      Finset.eq_univ_of_forall
        (fun a => Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, fun hab => hcon ⟨a, hab⟩⟩)
    rw [hf, Finset.card_univ, Fintype.card_fin, div_self hNne] at hub
    have hX : (1 : ℝ) / Real.exp 10 / 8 + 1 / Real.exp 10 / 8 < 1 / 16 := by
      linarith [h1]
    have hub3 : (1 : ℝ) < 1 / 16 :=
      calc (1 : ℝ) ≤ _ := hub
        _ ≤ _ := hsum
        _ < 1 / 16 := hX
    norm_num at hub3
  have hF := hBFin r (Mint84.band_vacuous84 _ _) hBFr
  have hT := hBTin r (Mint84.band_vacuous84 _ _) hBTr
  obtain ⟨i, hi⟩ := hF
  obtain ⟨j, hj⟩ := hT
  rw [Mint80.weight_all_false80] at hi
  rw [Mint79.weight_all_true79] at hj
  have hle := hhalf r
  have hle2 := hon r
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  omega

/-- COROLLARY (DISCHARGED): `SampleHalfSelect85` is refuted
too, via the Mint86 identity `HalfSelect86 ↔
SampleHalfSelect85` — the halving route's selector step is
closed, not merely open. -/
theorem sampleHalfSelect87_refuted : ¬ Mint85.SampleHalfSelect85 :=
  fun h => halfSelect87_refuted
    (Mint86.halfSelect86_of_sampleHalfSelect85 h)

/-! ## The discharged construction around the refutation -/

/-- DISCHARGED (the explicit rule, Mint86 by application):
the choice bit is `halfBit86`; on the selected half
`x` is contained.  This is the part of the preset story
that survives: the halves are sample-selected, only the
bit is x-dependent. -/
theorem halfChoice87 {n : Nat} (x : Fin n → Bool) {k r : Nat}
    (hr0 : 0 < r) (hcont : Mint78.WindowContains78 x k r) :
    (Mint86.halfBit86 x k r = false →
      Mint78.WindowContains78 x k ((r + 1) / 2)) ∧
    (Mint86.halfBit86 x k r = true →
      Mint78.WindowContains78 x (Mint86.halfMid86 k r)
        (r - (r + 1) / 2)) :=
  Mint86.halfChoice86 x hr0 hcont

/-- DISCHARGED (the selector gate, Mint86 by application):
for any preset windows the per-coin midpoint-threshold
gates of degree `≤ n` exist (Mint70 interpolation), so the
gate half of any selector construction is always
available. -/
theorem selectorGate87 {n k r : Nat} :
    ∃ S : PolyF2Gate (Fin n × Fin 2), S.DegreeBound n ∧
      ∀ (x : Fin n → Bool),
        S.eval (oneHotVec x) = Mint43.thrBit (Mint86.halfMid86 k r) x :=
  Mint86.halfSelectorGate86

/-- DISCHARGED (the panel on the chosen half, Mint86 by
application): on a positioned on-interface window with the
selector band `A = 0`, `B = 1`, the composed gate reads
`thrBit` through an interpolator of degree `< (r+1)/2` —
the halved budget.  The reading is fine; the preset that
would feed it one window per coin for all `x` is what
fails. -/
theorem panelChosen87 {n r k j : Nat} (hr0 : 0 < r) (hk : k + r ≤ n)
    (x : Fin n → Bool) (hcont : Mint78.WindowContains78 x k r)
    (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < (r + 1) / 2) ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) =
        Mint43.thrBit j x :=
  Mint86.halfPanelChosen86 hr0 hk x hcont A B hA hB

/-- DISCHARGED (error accounting, Mint86 by application):
band `ε/2` + subfamily `ε/8` fold to `5ε/8 ≤ ε`. -/
theorem halfError87 {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2 :=
  Mint86.halfError86 hε0 hε4

/-- DISCHARGED (the identity, Mint86 by application):
`HalfSelect86 ↔ SampleHalfSelect85` — the refutation
above therefore closes both. -/
theorem halfSelect_iff85_87 :
    Mint86.HalfSelect86 ↔ Mint85.SampleHalfSelect85 :=
  Mint86.halfSelect_iff85

/-- DISCHARGED CONDITIONAL (Mint86 by application, now
vacuous): conditional on `HalfSelect86`, on good `∧ Bset`
coins a degree-`< (n+2)/2` interpolator reads `thrBit`.
The conditional reading itself is correct; its premise is
refuted above, so it discharges no instance. -/
theorem halfSelectRead87 (hS : Mint86.HalfSelect86)
    (n : Nat) (hn : 10 ≤ n) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (x : Fin n → Bool) (j : Nat)
    (r : Fin (n ^ (Mint57.ceilDiv10 n)))
    (hgood : ¬Mint75.BandBad75 n x ε (Mint77.canonicalOf77 n r)) :
    ∃ (Bset : Fin (n ^ (Mint57.ceilDiv10 n)) → Prop)
      (_ : DecidablePred Bset),
      ((((Finset.univ.filter (fun r => ¬Bset r)).card : ℝ) /
        ((n ^ (Mint57.ceilDiv10 n) : Nat) : ℝ)) ≤ ε / 8) ∧
      (Bset r →
        ∃ G : PolyF2Gate (Fin n × Fin 2),
          (∀ s ∈ G.mons, s.card < (n + 2) / 2) ∧
          G.eval (oneHotVec x) = Mint43.thrBit j x) :=
  Mint86.halfSelectRead86 hS n hn ε hε0 hε4 x j r hgood

/-- DISCHARGED (reduction): `ProductCoin78 → ProductCoin77`. -/
theorem productCoin77_of_productCoin78_87 {Dfun : Nat → ℝ → Nat}
    (hP : Mint78.ProductCoin78 Dfun) : Mint77.ProductCoin77 Dfun :=
  Mint86.productCoin77_of_productCoin78_86 hP

/-- Verdict record for Mint87 (content-carrying): the
preset-alignment step and its Mint85 form are refuted;
the explicit rule, the selector gate, the panel reading,
the error accounting and the identity hold independently
of the refutation. -/
theorem mint87_verdict :
    ¬ Mint86.HalfSelect86 ∧
    ¬ Mint85.SampleHalfSelect85 ∧
    (∀ {n : Nat} (x : Fin n → Bool) {k r : Nat}, 0 < r →
      Mint78.WindowContains78 x k r →
      (Mint86.halfBit86 x k r = false →
        Mint78.WindowContains78 x k ((r + 1) / 2)) ∧
      (Mint86.halfBit86 x k r = true →
        Mint78.WindowContains78 x (Mint86.halfMid86 k r)
          (r - (r + 1) / 2))) ∧
    (∀ {n k r : Nat}, ∃ S : PolyF2Gate (Fin n × Fin 2),
      S.DegreeBound n ∧ ∀ (x : Fin n → Bool),
        S.eval (oneHotVec x) = Mint43.thrBit (Mint86.halfMid86 k r) x) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 4 →
      ε / 2 + ε / 8 ≤ ε ∧ ε / 8 + ε / 8 ≤ ε / 4 ∧ ε / 4 + ε / 4 ≤ ε / 2) ∧
    (∀ (Dfun : Nat → ℝ → Nat), Mint78.ProductCoin78 Dfun → Mint77.ProductCoin77 Dfun) ∧
    ¬ Mint83.HalvingStep83 :=
  ⟨halfSelect87_refuted,
   sampleHalfSelect87_refuted,
   fun {_n} x {_k _r} hr0 hcont => halfChoice87 x hr0 hcont,
   fun {_n _k _r} => selectorGate87,
   fun {_ε} h0 h4 => halfError87 h0 h4,
   fun _ h => productCoin77_of_productCoin78_87 h,
   Mint84.halvingStep_refuted84⟩

#print axioms halfSelect87_refuted
#print axioms sampleHalfSelect87_refuted
#print axioms halfChoice87
#print axioms selectorGate87
#print axioms panelChosen87
#print axioms halfError87
#print axioms halfSelect_iff85_87
#print axioms halfSelectRead87
#print axioms productCoin77_of_productCoin78_87
#print axioms mint87_verdict

end Mint87

end FrontierB3bMint
