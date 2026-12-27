/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_114
  (`UniformPointwise113` attack: the uniform pointwise reading,
  P fixed before x — the irreducible core):

  Mint113 isolated `UniformPointwise113` = `Mint112.PointwiseOnWindow112`:
  a single degree-`≤ Dfun89 n eps` family `P` (fixed before `x` and
  `j`) reading `thrBit j x` on every window-good canonical coin.
  Its per-pair gate genuinely depends on `x`, because the per-pair
  window `[k, k+width)` is positioned from the sampled mean, which
  depends on `x`.  This mint discharges everything in that picture
  except the selection itself:

  * THE UNIFORM PER-WINDOW CATALOG (DISCHARGED, new in this mint):
    for every window `(k, width)` with `0 < width` and every `j`,
    there is a gate `G` of monomial degree `< width` reading
    `thrBit j x` on EVERY `x` in the window (`windowGateExists114`,
    Mint88's unrestricted engine with the genuine threshold
    profile `i ↦ [j ≤ k+i]`, Mint75's `interp_read75` mechanism).
    The gate depends only on `(n, k, width, j)` — never on `x`.

  * THE CATALOG BOUNDS (DISCHARGED, new in this mint): every
    per-pair window position satisfies `k ≤ n` (`windowPos_le_n114`,
    from `WindowContains78` and `weight_le78`), so the catalog of
    possible window positions is finite (`≤ n+1` positions); the
    width bound is Mint113's raw bound at `eps/2`.

  * THE PER-PAIR WIRING VIA THE CATALOG (DISCHARGED, new in this
    mint): on every window-good pair, the Mint113 per-pair window
    at `eps/2` plugged into the catalog gate reads `thrBit j x`
    (`perPairCatalogGate114`).  The only remaining `x`-dependence
    is the choice of catalog entry `(k, width)` — the gate itself
    is now `x`-independent given the entry.

  * DEGREE ABSORPTION (CONDITIONAL, discharged): under
    `WindowWidth113` every window-good pair admits a
    `Dfun89`-bounded catalog gate (`perPairAbsorbed114`).

  * THE FULL-RANGE UNIFORM FAMILY (DISCHARGED, new in this mint):
    the catalog entry `(0, n+1)` is a single gate per `j` reading
    `thrBit` on every `x` (`fullRangeGate114`), hence a uniform
    family `P` fixed before `x` exists at degree `≤ n`
    (`uniformFamilyDegreeN114`) — the degree gap `n` vs `Dfun89`
    is exactly the residue.  In particular uniformity follows
    unconditionally if `n+1 ≤ Dfun89 n eps` (`uniform_of_large_Dfun114`).

  * THE IRREDUCIBLE REMAINDER (named, NOT discharged):
    `UniformPointwise114` (= `Mint113.UniformPointwise113`): a
    single catalog entry per `(r, j)` — a selector that picks,
    from the coin `r` alone, the window the sampled mean of the
    unknown `x` will land in.  No library lemma provides it:
    the catalog has `n+1` positions and the window-good event
    only pins the true weight to a window positioned by the
    sampled mean of `x` itself.  The numeric `WindowWidth113`
    is retained as the degree-budget field.  `UniformPointwise114`
    already implies the whole Mint54 chain (discharged below).

  Verdict: PARTIAL with the single minimal named sub-field
  `UniformPointwise114` (and the numeric `WindowWidth114` for
  the degree budget).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint113

namespace FrontierB3bMint

open Filter Classical

namespace Mint114

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint113's `OneStep113`. -/
def OneStep114 : Prop :=
  Mint113.OneStep113

/-- DISCHARGED: `OneStep114` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep114_iff :
    OneStep114 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint113.oneStep113_iff

/-- NAMED SUB-FIELD `ComposedPointwise114` (NOT discharged): Mint113's
`ComposedPointwise113` (= `Mint73.ComposedPointwise73 Dfun89`).
Retained as the original alias field; the strictly smaller
minimal remainder is `UniformPointwise114` below. -/
def ComposedPointwise114 : Prop :=
  Mint113.ComposedPointwise113

/-- DISCHARGED: `ComposedPointwise114` is definitionally Mint73's
composed-pointwise field at `Dfun89`. -/
theorem composedPointwise114_iff :
    ComposedPointwise114 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint113.composedPointwise113_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep114`. -/
theorem onestep114_of_composed114 (h : ComposedPointwise114) :
    OneStep114 :=
  Mint113.onestep113_of_composed113 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise114` (NOT discharged):
Mint113's `UniformPointwise113` = `Mint112.PointwiseOnWindow112` —
existence of the degree-`≤ Dfun89 n eps` family `P`, fixed before
`x` and `j`, reading `thrBit j x` pointwise on every window-good
canonical coin (window at `eps/2`).  What this mint discharges
around it is the uniform per-window catalog below; the selection
of one catalog entry per `(r, j)` is the irreducible core. -/
def UniformPointwise114 : Prop :=
  Mint113.UniformPointwise113

/-- DISCHARGED: `UniformPointwise114` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise114_iff :
    UniformPointwise114 ↔ Mint112.PointwiseOnWindow112 :=
  Mint113.uniformPointwise113_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise114`. -/
theorem composed114_of_uniform114 (h : UniformPointwise114) :
    ComposedPointwise114 :=
  Mint113.composed113_of_uniform113 h

/-- DISCHARGED (reduction): the minimal remainder implies `OneStep114`. -/
theorem onestep114_of_uniform114 (h : UniformPointwise114) :
    OneStep114 :=
  Mint113.onestep113_of_uniform113 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth114` (NOT discharged):
Mint113's `WindowWidth113` — the raw half-width window size
`2 * delta79(n, eps/2) * n + 2` fits in `Dfun89 n eps`. -/
def WindowWidth114 : Prop :=
  Mint113.WindowWidth113

/-! ## The uniform per-window catalog (DISCHARGED, new in this mint) -/

/-- DISCHARGED, NEW in this mint (the uniform per-window gate):
for every window `(k, width)` with `0 < width` and every `j`,
Mint88's unrestricted engine with the genuine threshold profile
`i ↦ [j ≤ k+i]` gives a gate of monomial degree `< width`
reading `thrBit j x` on every `x` whose weight lies in the
window.  The gate depends only on `(n, k, width, j)` — never on
`x`; this is Mint75's `interp_read75` mechanism in Mint88's
unrestricted form, so no `k + width ≤ n` hypothesis is needed. -/
theorem windowGateExists114 {n k width j : Nat} (hr : 0 < width) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < width) ∧
      ∀ (x : Fin n → Bool) (i : Fin width), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hval⟩ :=
    Mint88.interpUnrestricted88 (n := n) (r := width) (k := k) hr
      (fun i : Fin width => if j ≤ k + i.val then (1 : ZMod 2) else 0)
  refine ⟨G, hdeg, ?_⟩
  intro x i h
  rw [hval x i h]
  simp only [Mint43.thrBit, h]

/-- DISCHARGED (per-window degree bound): the catalog gate has
`DegreeBound width`. -/
theorem windowGateDegreeBound114 {n k width j : Nat} (hr : 0 < width) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound width ∧
      ∀ (x : Fin n → Bool) (i : Fin width), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hval⟩ := windowGateExists114 (n := n) (k := k) hr
  exact ⟨G, fun s hs => le_of_lt (hdeg s hs), hval⟩

/-- DISCHARGED (the catalog gate on a positioned window): if `x`
lies in the window `(k, width)`, the catalog gate reads
`thrBit j x`. -/
theorem windowGateReads114 {n k width j : Nat} (hr : 0 < width)
    (x : Fin n → Bool) (hpos : Mint78.WindowContains78 x k width) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < width) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hval⟩ := windowGateExists114 (n := n) (k := k) hr
  obtain ⟨i, hi⟩ := hpos
  exact ⟨G, hdeg, hval x i hi⟩

/-! ## The catalog bounds (DISCHARGED, new in this mint) -/

/-- DISCHARGED, NEW in this mint (finite catalog positions):
every window position containing `x` satisfies `k ≤ n`, since
`weight x = k + i ≤ n`.  The catalog of window positions a
per-pair window can occupy is therefore finite (`≤ n+1`
positions); only the width is unbounded a priori, controlled
by `WindowWidth114` below. -/
theorem windowPos_le_n114 {n : Nat} (x : Fin n → Bool) {k width : Nat}
    (hpos : Mint78.WindowContains78 x k width) : k ≤ n := by
  obtain ⟨i, hi⟩ := hpos
  have h := Mint78.weight_le78 x
  omega

/-- DISCHARGED (catalog positions at `eps/2`): on every
window-good canonical coin, the per-pair window position is
`≤ n` and its width satisfies Mint113's raw bound at `eps/2`. -/
theorem perPairCatalogBounds114 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    ∃ (k width : Nat), 0 < width ∧ k ≤ n ∧
      Mint78.WindowContains78 x k width ∧
      (width : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 := by
  obtain ⟨k, kwidth, hr0, hcont, hrw⟩ :=
    Mint113.perPairWindowHalf113 n hn x ε hε0 hε4 r h
  exact ⟨k, kwidth, hr0, windowPos_le_n114 x hcont, hcont, hrw⟩

/-! ## The per-pair wiring via the catalog (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint (per-pair wiring via the
catalog): on every window-good pair, the Mint113 per-pair window
at `eps/2` plugged into the uniform catalog gate reads
`thrBit j x`.  The gate depends on `(k, width, j)` only; the
sole remaining `x`-dependence is the catalog entry selected by
the per-pair window. -/
theorem perPairCatalogGate114
    (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (k width : Nat) (G : PolyF2Gate (Fin n × Fin 2)),
      0 < width ∧ k ≤ n ∧ G.DegreeBound width ∧
      Mint78.WindowContains78 x k width ∧
      (width : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨k, kwidth, hr0, hk, hcont, hrw⟩ :=
    perPairCatalogBounds114 n hn x ε hε0 hε4 r h
  obtain ⟨G, hGdeg, hGval⟩ :=
    windowGateDegreeBound114 (n := n) (k := k) (width := kwidth) (j := j) hr0
  have hcont2 := hcont
  obtain ⟨i, hi⟩ := hcont
  exact ⟨k, kwidth, G, hr0, hk, hGdeg, hcont2, hrw, hGval x i hi⟩

/-! ## Degree absorption into `Dfun89` (DISCHARGED, conditional) -/

/-- DISCHARGED (conditional absorption): under `WindowWidth114`,
every window-good pair admits a `Dfun89`-bounded catalog gate
reading `thrBit j x` — the catalog gate's width is
`< 2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`. -/
theorem perPairAbsorbed114
    (hw : WindowWidth114) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      G.DegreeBound (Mint89.Dfun89 n ε) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨k, kwidth, G, _hr0, _hk, hGdeg, _hc, hrw, hval⟩ :=
    perPairCatalogGate114 n hn x ε hε0 hε4 r h j
  refine ⟨G, Mint113.perPairAbsorbed113 hGdeg ?_, hval⟩
  have hwidth := hw n ε hn hε0 hε4
  have hlt : (kwidth : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 := hrw
  have hle : (kwidth : ℝ) ≤ (Mint89.Dfun89 n ε : ℝ) :=
    le_of_lt (lt_of_lt_of_le hlt hwidth)
  exact_mod_cast hle

/-! ## The full-range uniform family (DISCHARGED, new in this mint) -/

/-- DISCHARGED (the full-range catalog entry): the window
`(0, n+1)` contains every weight, so its catalog gate is a
single gate per `j` reading `thrBit j x` on every `x`, of
degree `≤ n`. -/
theorem fullRangeGate114 {n j : Nat} :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
      ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨G, hdeg, hval⟩ :=
    windowGateExists114 (n := n) (k := 0) (width := n + 1) (j := j) (by omega)
  refine ⟨G, fun s hs => by have := hdeg s hs; omega, fun x => ?_⟩
  exact hval x ⟨Mint43.weight x, by
    have h := Mint78.weight_le78 x
    omega⟩ (by simp)

/-- DISCHARGED, NEW in this mint (a uniform family at degree
`n`): a family `P` fixed before `x` (independent of the coin
`r` and of the sampled mean) reading `thrBit j x` on every
window-good canonical coin, at degree bound `n` instead of
`Dfun89 n eps`.  This isolates the residue exactly: uniformity
is free, the `Dfun89` degree bound is not. -/
theorem uniformFamilyDegreeN114 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x := by
  have key : ∀ (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound n ∧
        ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit j x :=
    fun j => fullRangeGate114 (n := n) (j := j)
  choose G hGdeg hGval using key
  exact ⟨fun _r j => G j, fun _r j => hGdeg j,
    fun j _hj x _r => hGval j x⟩

/-- DISCHARGED (conditional uniformity): if `n+1 ≤ Dfun89 n eps`
throughout, the degree-`n` uniform family absorbs into
`Dfun89` and gives `UniformPointwise114`. -/
theorem uniform_of_large_Dfun114
    (hbig : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n + 1 ≤ Mint89.Dfun89 n ε) :
    UniformPointwise114 := by
  intro n ε hn hε0 hε4
  obtain ⟨P, hdeg, hread⟩ := uniformFamilyDegreeN114 n
  refine ⟨P, fun r j s hs =>
    le_trans (hdeg r j s hs) (le_of_lt (hbig n ε hn hε0 hε4)), ?_⟩
  intro j hj x r _hrwg
  exact hread j hj x r

/-! ## The minimal named remainder drives the whole chain (DISCHARGED) -/

/-- DISCHARGED (sufficiency): the minimal remainder implies Mint111's
canonical form `CanonicalComposed111`. -/
theorem canonical114_of_uniform114 (h : UniformPointwise114) :
    Mint111.CanonicalComposed111 :=
  Mint113.canonical113_of_uniform113 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction114 (hstep : OneStep114) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint113.construction113 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive114 (hstep : OneStep114) :
    Mint46.AW15_RecursiveConstruction :=
  Mint113.recursive113 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_114 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep114) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint113.assemblyVia54_113 hI3 hstep

/-- DISCHARGED (reduction): the minimal remainder implies the
recursive construction. -/
theorem recursive114_of_uniform114 (h : UniformPointwise114) :
    Mint46.AW15_RecursiveConstruction :=
  Mint113.recursive113_of_uniform113 h

/-- DISCHARGED (reduction): the minimal remainder implies the sharp
probabilistic construction. -/
theorem construction114_of_uniform114 (h : UniformPointwise114) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint113.construction113_of_uniform113 h

/-- DISCHARGED (reduction): the minimal remainder implies Mint42
whole-cube assembly. -/
theorem assembly114_of_uniform114 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise114) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint113.assembly113_of_uniform113 hI3 h

/-- Verdict record for Mint114 (content-carrying): the uniform
per-window catalog, its finite position bounds, the per-pair
wiring via the catalog, the conditional `Dfun89` absorption, and
the degree-`n` uniform family hold unconditionally; the whole
chain (recursive + sharp + whole-cube assembly) follows from the
single minimal named sub-field `UniformPointwise114` (and, via
the alias, from `ComposedPointwise114`); under `WindowWidth114`
every window-good pair admits a `Dfun89`-bounded catalog gate
(per pair, not yet uniform). -/
theorem mint114_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ {n k width j : Nat}, 0 < width →
      ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < width) ∧
        ∀ (x : Fin n → Bool) (i : Fin width), Mint43.weight x = k + i.val →
          G.eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r →
      ∃ (k width : Nat), 0 < width ∧ k ≤ n ∧
        Mint78.WindowContains78 x k width ∧
        (width : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2) ∧
    (∀ (n : Nat), ∃ (P : Fin (Mint111.RrCanon n) → Nat →
        PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (ComposedPointwise114 → OneStep114) ∧
    (UniformPointwise114 → OneStep114) ∧
    (UniformPointwise114 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise114 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (WindowWidth114 → ∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r → ∀ (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2),
        G.DegreeBound (Mint89.Dfun89 n ε) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x) := by
  refine ⟨fun hr => windowGateExists114 hr, ?_,
    fun n => uniformFamilyDegreeN114 n,
    fun h => onestep114_of_composed114 h,
    fun h => onestep114_of_uniform114 h,
    fun h => recursive114_of_uniform114 h,
    fun h => assembly114_of_uniform114 hI3 h, ?_⟩
  · intro n _hn x ε hε0 hε4 r h
    obtain ⟨k, kwidth, hr0, hk, hcont, hrw⟩ :=
      perPairCatalogBounds114 n _hn x ε hε0 hε4 r h
    exact ⟨k, kwidth, hr0, hk, hcont, hrw⟩
  · intro hw n hn x ε hε0 hε4 r h j
    exact perPairAbsorbed114 hw n hn x ε hε0 hε4 r h j

#print axioms oneStep114_iff
#print axioms composedPointwise114_iff
#print axioms onestep114_of_composed114
#print axioms uniformPointwise114_iff
#print axioms composed114_of_uniform114
#print axioms onestep114_of_uniform114
#print axioms windowGateExists114
#print axioms windowGateDegreeBound114
#print axioms windowGateReads114
#print axioms windowPos_le_n114
#print axioms perPairCatalogBounds114
#print axioms perPairCatalogGate114
#print axioms perPairAbsorbed114
#print axioms fullRangeGate114
#print axioms uniformFamilyDegreeN114
#print axioms uniform_of_large_Dfun114
#print axioms canonical114_of_uniform114
#print axioms construction114
#print axioms recursive114
#print axioms assemblyVia54_114
#print axioms recursive114_of_uniform114
#print axioms construction114_of_uniform114
#print axioms assembly114_of_uniform114
#print axioms mint114_verdict

end Mint114

end FrontierB3bMint
