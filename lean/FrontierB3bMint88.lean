/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_88
  (`InterpOvershoot83` attempt — Mint48 engine across the ⌈δn⌉ + 1
  overshoot, the last AW-side named field after the HalfSelect86
  breakdown):

  Mint83 REFUTED `OffTopCap82` (the `Hi ≤ n` cap) and isolated
  `InterpOvershoot83`: the raw sampled windows overshoot the
  Mint48 interface `k + r ≤ n` by at most `⌈δn⌉ + 1`
  (`Mint83.rawWindowBound83`), and the interpolator must read
  `thrBit` on those off-interface windows anyway.  Mint84
  refuted `HalvingStep83` and Mint87 refuted `HalfSelect86`, so
  `InterpOvershoot83` was the sole remaining AW-side named
  field.

  This mint DISCHARGES `InterpOvershoot83` (route (a)), by the
  observation that the Mint48 interface hypothesis is never
  used: Mint47's proof of `Mint46.AW15_InterpEngine` from the
  det-1 field (`mint46_interpEngine_of_detOne`) ignores its
  `_hk : k + r ≤ n` hypothesis entirely — the window gate
  `E_a = ∑_t a_t · C(weight, t)` interpolates any prescribed
  values on any weight window `[k, k+r)`, with monomial degree
  `< r`, whatever `k + r` is, because the evaluation identity
  only involves weights that occur (`weight ≤ n`) and binomial
  coefficients `C(k+i, t)` with `t < r`.  Windows whose top
  merely exceeds `n` are no different: the superfluous
  weights `> n` simply have no `x` on them.

  * THE UNRESTRICTED ENGINE (DISCHARGED, `interpUnrestricted88`):
    for every `n r k` with `0 < r` and every profile `c`, a
    gate of degree `< r` interpolates `c` on the window —
    NO `k + r ≤ n` hypothesis at all (`Mint48.AW15_BinomDetOne_proved`
    via `Mint47.exists_interpCoeffs` / `windowGate_interp` /
    `degreeBound_windowGate`).
  * THE OVERSHOOT INTERPOLATOR (DISCHARGED, `interpOvershoot88`):
    exactly `InterpOvershoot83` — the raw overshoot windows
    (`k + r ≤ n + ⌈δn⌉ + 1`) are read by the engine at
    degree `< r`.  The weight-`n` point is read by the same
    engine (no selector needed); Mint82's top selector
    (`Mint82.topReads82`) is discharged as the alternative
    route for the `w = n` endpoint (`interpOvershootSplit88`).
  * THE COMPOSED OVERSHOOT READING (DISCHARGED,
    `positionedCorrect88` / `overshootGoodPair88`): with the
    selector-band inputs (`A = 0`, `B = 1`) the composed gate
    reads `thrBit` on overshoot windows, and on every good
    pair (`n ≥ 10`) by Mint83's raw window + overshoot bound.
  * THE FIREWALL (DISCHARGED): the sampled top argument
    (`Hi = (sw/s + δ)·n` overshoots, `δ > 1` at `n = 10`) is
    the WINDOW's position, not the engine's hypothesis — the
    engine reads windows wherever they are, so the refuted
    cap never blocks the interpolation.

  Verdict: CLOSED for `InterpOvershoot83`.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint87

open Filter Classical

namespace FrontierB3bMint

namespace Mint88

/-! ## The unrestricted interpolation engine -/

/-- DISCHARGED (the unrestricted Mint48 engine): for every
`n r k` with `0 < r` and every profile `c : Fin r → ZMod 2`,
some gate of monomial degree `< r` interpolates `c` on the
weight window `[k, k+r)` — with NO `k + r ≤ n` hypothesis.
Proof is Mint47's engine construction with the unused
`_hk` branch dropped; the det-1 field is Mint48's proved
`AW15_BinomDetOne`. -/
theorem interpUnrestricted88 {n r k : Nat} (hr : 0 < r) (c : Fin r → ZMod 2) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = c i := by
  obtain ⟨a, ha⟩ :=
    Mint47.exists_interpCoeffs Mint48.AW15_BinomDetOne_proved r k c
  refine ⟨Mint47.windowGate (Finset.univ : Finset (Fin n)) a, ?_, ?_⟩
  · intro s hs
    have h := Mint47.degreeBound_windowGate hr (Finset.univ : Finset (Fin n)) a s hs
    omega
  · intro x i hw
    apply Mint47.windowGate_interp (Finset.univ : Finset (Fin n)) k a c ha x i
    rw [Mint47.weightOn_univ]
    exact hw

/-! ## The overshoot interpolation lemma (route (a)) -/

/-- DISCHARGED: `InterpOvershoot83` — the Mint48 engine across
the `⌈δn⌉ + 1` overshoot.  The bound
`k + r ≤ n + ⌈δn⌉ + 1` is discharged (Mint83
`rawWindowBound83`) and the reading follows from the
unrestricted engine; the weight-`n` point is read by the
same engine. -/
theorem interpOvershoot88 : Mint83.InterpOvershoot83 := by
  intro n k r j hr _hk x hcont
  obtain ⟨i, hi⟩ := hcont
  obtain ⟨G, hdeg, hval⟩ :=
    interpUnrestricted88 (n := n) (r := r) (k := k) hr (fun _ => Mint43.thrBit j x)
  exact ⟨G, hdeg, hval x i hi⟩

/-- DISCHARGED (the same reading via Mint82's top selector
for the weight-`n` endpoint): interior weights (`weight < n`)
by the engine, `weight = n` by Mint82's constant-`1` top
gate (with `j ≤ n`; for `j > n` the zero gate reads
`thrBit = 0`).  This exhibits route (a)'s
weight-n-via-selector / interior-via-engine decomposition as
a formal implication. -/
theorem interpOvershootSplit88 {n k r j : Nat} (hr : 0 < r)
    (_hk : k + r ≤ n + Nat.ceil (Mint79.delta79 n (1 / 8 : ℝ) * (n : ℝ)) + 1)
    (hj : j ≤ n) (x : Fin n → Bool)
    (hcont : Mint78.WindowContains78 x k r) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  by_cases htop : Mint43.weight x = n
  · exact ⟨⟨{∅}⟩, fun s hs => by
      have hs' : s = ∅ := Finset.mem_singleton.mp hs
      subst hs'
      rw [Finset.card_empty]
      exact hr, Mint82.topReads82 hj x htop⟩
  · have hlt : Mint43.weight x < n :=
      Nat.lt_of_le_of_ne (Mint78.weight_le78 x) htop
    obtain ⟨i, hi⟩ := hcont
    obtain ⟨G, hdeg, hval⟩ :=
      interpUnrestricted88 (n := n) (r := r) (k := k) hr (fun _ => Mint43.thrBit j x)
    exact ⟨G, hdeg, hval x i hi⟩

/-- DISCHARGED (the `j > n` weight-`n` endpoint, for
completeness of the split): `thrBit j x = 0` there, read by
the zero gate. -/
theorem topZero88 {n j : Nat} (hnj : n < j) (x : Fin n → Bool)
    (hw : Mint43.weight x = n) :
    (⟨∅⟩ : PolyF2Gate (Fin n × Fin 2)).eval (oneHotVec x) = Mint43.thrBit j x := by
  have hthr : Mint43.thrBit j x = 0 := by
    unfold Mint43.thrBit
    split_ifs with h
    · exfalso; omega
    · rfl
  rw [hthr]
  simp [PolyF2Gate.eval]

/-! ## The composed overshoot reading -/

/-- DISCHARGED (composed overshoot reading): on any
overshoot window (`k + r ≤ n + ⌈δn⌉ + 1`) containing `x`,
with the selector-band inputs `A = 0`, `B = 1`, an
interpolator of degree `< r` exists and the composed gate
reads `thrBit` — Mint74's orientation-2 panel
(`Mint78.selector_window78`) over the overshoot engine. -/
theorem positionedCorrect88 {n r k j : Nat} (hr : 0 < r)
    (_hk : k + r ≤ n + Nat.ceil (Mint79.delta79 n (1 / 8 : ℝ) * (n : ℝ)) + 1)
    (x : Fin n → Bool) (hpos : Mint78.WindowContains78 x k r)
    (A B : PolyF2Gate (Fin n × Fin 2))
    (hA : A.eval (oneHotVec x) = 0) (hB : B.eval (oneHotVec x) = 1) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      (Mint74.ComposedGate74 A B G).eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hG⟩ :=
    interpUnrestricted88 (n := n) (r := r) (k := k) hr (fun _ => Mint43.thrBit j x)
  obtain ⟨i, hi⟩ := hpos
  exact ⟨G, hdeg, Mint78.selector_window78 hA hB (hG x i hi)⟩

/-- DISCHARGED (firewall — good pair, overshoot reading):
on every good pair (`n ≥ 10`) Mint83's raw window gives a
window containing `x` and `rawWindowBound83` bounds its top
by `n + ⌈δn⌉ + 1`; the overshoot engine reads `thrBit` on
it with degree `< r`, `(r:ℝ) < 2δn + 2`.  The sampled top's
overshoot (the refuted cap's territory) never blocks the
reading. -/
theorem overshootGoodPair88 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool)
    (ε : ℝ) (σ : Fin (Mint57.ceilDiv10 n) → Fin n)
    (h : ¬Mint75.BandBad75 n x ε σ) (j : Nat) :
    ∃ (k r : Nat), 0 < r ∧ Mint78.WindowContains78 x k r ∧
      (r : ℝ) < 2 * (Mint79.delta79 n ε * (n : ℝ)) + 2 ∧
      Nat.ceil (((Mint46.sampleWeight x σ : ℝ) /
          ((Mint57.ceilDiv10 n : Nat) : ℝ) +
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) * (n : ℝ)) ≤
        n + Nat.ceil (Mint79.delta79 n ε * (n : ℝ)) + 1 ∧
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨k, r, hr0, hcont, hrw⟩ := Mint83.rawWindow83 n hn x ε σ h
  refine ⟨k, r, hr0, hcont, hrw, Mint83.rawWindowBound83 n hn x ε σ, ?_⟩
  obtain ⟨i, hi⟩ := hcont
  obtain ⟨G, hdeg, hval⟩ :=
    interpUnrestricted88 (n := n) (r := r) (k := k) hr0 (fun _ => Mint43.thrBit j x)
  exact ⟨G, hdeg, hval x i hi⟩

/-! ## Discharged reductions around the closeout -/

/-- DISCHARGED (reduction): the Mint83 refutation of the
off-top cap, by application — unchanged, and no longer a
blocker for the interpolation reading. -/
theorem offTopCapRefuted88 : ¬ Mint82.OffTopCap82 :=
  Mint83.offTopCap_refuted83

/-- DISCHARGED (reduction): `interpEngine78` (Mint78's
on-interface positioned reading) is the `k + r ≤ n` special
case of `interpUnrestricted88`. -/
theorem interpEngineOn88 {n r k j : Nat} (hr : 0 < r) (_hk : k + r ≤ n)
    (x : Fin n → Bool) (hpos : Mint78.WindowContains78 x k r) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨G, hdeg, hval⟩ :=
    interpUnrestricted88 (n := n) (r := r) (k := k) hr (fun _ => Mint43.thrBit j x)
  exact ⟨G, hdeg, hval x i hi⟩

/-- DISCHARGED (reduction): Mint48's engine, by application. -/
theorem interpEngine88 : Mint46.AW15_InterpEngine :=
  Mint48.interpEngine

/-- Verdict record for Mint88 (content-carrying): the
unrestricted engine, the overshoot interpolator
(`InterpOvershoot83` CLOSED), its split form, the composed
overshoot reading, the good-pair firewall, and the cap
refutation hold unconditionally. -/
theorem mint88_verdict :
    Mint83.InterpOvershoot83 ∧
    (∀ {n r k : Nat}, 0 < r → ∀ (c : Fin r → ZMod 2),
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
        ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
          G.eval (oneHotVec x) = c i) ∧
    (∀ {n r k j : Nat}, 0 < r →
      k + r ≤ n + Nat.ceil (Mint79.delta79 n (1 / 8 : ℝ) * (n : ℝ)) + 1 →
      ∀ (x : Fin n → Bool), Mint78.WindowContains78 x k r →
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    ¬ Mint82.OffTopCap82 :=
  ⟨interpOvershoot88,
   fun hr c => interpUnrestricted88 hr c,
   fun {n r k j} hr hk x hcont => by
     have h := interpOvershoot88 (n := n) (k := k) (r := r) (j := j) hr hk x hcont
     exact h,
   offTopCapRefuted88⟩

#print axioms interpUnrestricted88
#print axioms interpOvershoot88
#print axioms interpOvershootSplit88
#print axioms topZero88
#print axioms positionedCorrect88
#print axioms overshootGoodPair88
#print axioms offTopCapRefuted88
#print axioms interpEngineOn88
#print axioms interpEngine88
#print axioms mint88_verdict

end Mint88

end FrontierB3bMint
