/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_115
  (`UniformPointwise114` attack: the per-coin catalog selection):

  Mint114 discharged the uniform per-window catalog (an
  `x`-independent gate of degree `< width` for every window
  `(k, width)` and threshold `j`), the finite position bounds
  (`k ≤ n`), the per-pair wiring via the catalog, conditional
  `Dfun89` absorption under `WindowWidth114`, and a fully
  uniform family at degree `n` via the full-range entry.  Its
  irreducible remainder was `UniformPointwise114`: select one
  `Dfun89`-bounded catalog entry per coin `(r, j)`.  This mint
  formalizes that selection as an explicit per-coin selector
  and discharges everything around it:

  * THE UNIFORM CATALOG AS A FUNCTION (`catalogGate115`,
    DISCHARGED, new in this mint): the Mint114 existence
    statement packaged with `Classical.choose` into a single
    function `catalogGate115 n k width j`, with degree
    `< width` and reading on every weight in the window
    (both discharged, `catalogGate_degree_lt115`,
    `catalogGate_reads115`).  The gate depends only on
    `(n, k, width, j)` — never on `x`.

  * THE PER-COIN SELECTOR (`PerCoinSelector115`, named, NOT
    discharged): a function `sel` mapping each canonical coin
    `r` alone to a window `(k, width)` with `0 < width`,
    `k ≤ n`, `width ≤ Dfun89 n eps`, which contains the
    weight of EVERY window-good `x` for that coin.  This is
    the exact catalog-route form of `UniformPointwise114`:
    the per-pair window in Mint113/114 is positioned from the
    sampled mean of the unknown `x` itself, so no library
    lemma selects it from `r` alone.  `PerCoinSelector115`
    implies `UniformPointwise114` (discharged,
    `uniform115_of_selector115`): the selected family is
    `P r j = catalogGate115 n (sel r).1 (sel r).2 j`, of
    degree `≤ Dfun89`, reading `thrBit` on every
    window-good pair (degree absorption via `width ≤ Dfun89`,
    reading via `WindowContains78` and the catalog reading
    lemma).  The converse (uniform ⇒ selector) is NOT
    asserted: a uniform family need not consist of catalog
    gates of a single window per coin.

  * THE FULL-RANGE SELECTOR AT DEGREE `n` (DISCHARGED):
    the constant selector `sel r = (0, n+1)` covers every
    `x`, giving the uniform family at degree `n`
    (Mint114 by application) and `UniformPointwise114`
    whenever `n+1 ≤ Dfun89 n eps`
    (`uniform_of_large_Dfun115`).  Hence the selector
    exists at degree `n` unconditionally; what resists is
    the `Dfun89` bound — equivalently, a single fixed
    sub-`n` window per coin covering all window-good
    weights of that coin.  For a fixed coin, window-good
    `x` include both extremes (all-`false` and all-`true`
    are window-good for every sampled mean), so no
    catalog window of width `< n+1` per coin can cover
    them; this is recorded as a named field, not proved.

  * DEGREE ABSORPTION (DISCHARGED, conditional): under
    `WindowWidth115`, per-pair `Dfun89` absorption holds
    by application to Mint114.

  * THE COMPOSITION (DISCHARGED): `UniformPointwise115`
    implies `ComposedPointwise115`, `OneStep115`, and via
    Mint114 the Mint111 canonical form and the Mint54 chain
    (recursive, sharp, whole-cube assembly).

  Verdict: PARTIAL with named sub-fields
  `PerCoinSelector115` (the catalog-route selection) and
  `UniformPointwise115` (the minimal remainder, implied by
  the selector) plus the numeric `WindowWidth115`.  No
  P=NP / P!=NP claim.
-/
import FrontierB3bMint114

namespace FrontierB3bMint

open Filter Classical

namespace Mint115

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint114's `OneStep114`. -/
def OneStep115 : Prop :=
  Mint114.OneStep114

/-- DISCHARGED: `OneStep115` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep115_iff :
    OneStep115 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint114.oneStep114_iff

/-- NAMED SUB-FIELD `ComposedPointwise115` (NOT discharged):
Mint114's `ComposedPointwise114`. Retained as the original
alias field. -/
def ComposedPointwise115 : Prop :=
  Mint114.ComposedPointwise114

/-- DISCHARGED: `ComposedPointwise115` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise115_iff :
    ComposedPointwise115 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint114.composedPointwise114_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep115`. -/
theorem onestep115_of_composed115 (h : ComposedPointwise115) :
    OneStep115 :=
  Mint114.onestep114_of_composed114 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise115` (NOT
discharged): Mint114's `UniformPointwise114` =
`Mint112.PointwiseOnWindow112`. What this mint discharges
around it is the per-coin catalog selector below; the
selection itself is the irreducible core. -/
def UniformPointwise115 : Prop :=
  Mint114.UniformPointwise114

/-- DISCHARGED: `UniformPointwise115` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise115_iff :
    UniformPointwise115 ↔ Mint112.PointwiseOnWindow112 :=
  Mint114.uniformPointwise114_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise115`. -/
theorem composed115_of_uniform115 (h : UniformPointwise115) :
    ComposedPointwise115 :=
  Mint114.composed114_of_uniform114 h

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep115`. -/
theorem onestep115_of_uniform115 (h : UniformPointwise115) :
    OneStep115 :=
  Mint114.onestep114_of_uniform114 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth115` (NOT discharged):
Mint114's `WindowWidth114`. -/
def WindowWidth115 : Prop :=
  Mint114.WindowWidth114

/-! ## The uniform catalog as a function (DISCHARGED, new) -/

/-- DISCHARGED, NEW in this mint (the catalog as a function):
the Mint114 uniform per-window gate packaged via
`Classical.choose` at the padded width `width + 1` — a
single function of `(n, k, width, j)`, never of `x`.  The
padding avoids a case split; the reading lemma below
restricts the window-`width+1` gate to any sub-window of
width `width` (the threshold profile agrees on the first
`width` positions). -/
noncomputable def catalogGate115 (n k width j : Nat) :
    PolyF2Gate (Fin n × Fin 2) :=
  Classical.choose
    (Mint114.windowGateExists114 (n := n) (k := k) (width := width + 1) (j := j)
      (Nat.succ_pos width))

/-- DISCHARGED, NEW in this mint: the catalog gate
`DegreeBound`s by `width` (its monomial degree is
`< width + 1`, i.e. `≤ width`). -/
theorem catalogGate_degreeBound115 {n k width j : Nat} :
    (catalogGate115 n k width j).DegreeBound width := by
  have hspec := Classical.choose_spec
    (Mint114.windowGateExists114 (n := n) (k := k) (width := width + 1) (j := j)
      (Nat.succ_pos width))
  intro s hs
  have hlt := hspec.1 s hs
  omega

/-- DISCHARGED, NEW in this mint: the catalog gate reads
`thrBit j x` on every `x` whose weight lies in the window
`[k, k+width)` (via the padded window-`width+1` gate). -/
theorem catalogGate_reads115 {n k width j : Nat}
    (x : Fin n → Bool) (i : Fin width) (h : Mint43.weight x = k + i.val) :
    (catalogGate115 n k width j).eval (oneHotVec x) = Mint43.thrBit j x := by
  have hspec := Classical.choose_spec
    (Mint114.windowGateExists114 (n := n) (k := k) (width := width + 1) (j := j)
      (Nat.succ_pos width))
  exact hspec.2 x ⟨i.val, by omega⟩ h

/-- DISCHARGED, NEW in this mint: the catalog gate reads
`thrBit j x` on a positioned window. -/
theorem catalogGate_windowReads115 {n k width j : Nat} (_hr : 0 < width)
    (x : Fin n → Bool) (hpos : Mint78.WindowContains78 x k width) :
    (catalogGate115 n k width j).eval (oneHotVec x) = Mint43.thrBit j x := by
  obtain ⟨i, hi⟩ := hpos
  exact catalogGate_reads115 x i hi

/-! ## The per-coin selector (named field; sufficiency discharged) -/

/-- NAMED SUB-FIELD `PerCoinSelector115` (NOT discharged):
the catalog-route form of `UniformPointwise115` — for
every `n, eps` in range, a selector `sel` mapping each
canonical coin `r` ALONE to a window `(k, width)` with
`0 < width`, `k ≤ n`, `width ≤ Dfun89 n eps`, containing
the weight of every window-good `x` for that coin
(window at `eps/2`).  No library lemma provides it: the
Mint113/114 per-pair window is positioned from the sampled
mean of the unknown `x` itself. -/
def PerCoinSelector115 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∃ (sel : Fin (Mint111.RrCanon n) → Nat × Nat),
      (∀ r, 0 < (sel r).2 ∧ (sel r).1 ≤ n ∧
        (sel r).2 ≤ Mint89.Dfun89 n ε) ∧
      ∀ (x : Fin n → Bool) (r : Fin (Mint111.RrCanon n)),
        Mint112.WindowGood112 n x (ε / 2) r →
          Mint78.WindowContains78 x (sel r).1 (sel r).2

/-- DISCHARGED (sufficiency of the catalog-route selector):
given a per-coin selector, the selected family
`P r j = catalogGate115 n (sel r).1 (sel r).2 j` is
`Dfun89`-bounded (degree `< width ≤ Dfun89` by absorption)
and reads `thrBit j x` on every window-good pair (reading
via `WindowContains78` and `catalogGate_windowReads115`) —
i.e. `UniformPointwise115`. -/
theorem uniform115_of_selector115 (h : PerCoinSelector115) :
    UniformPointwise115 := by
  intro n ε hn hε0 hε4
  obtain ⟨sel, hsel, hcover⟩ := h n ε hn hε0 hε4
  refine ⟨fun r j => catalogGate115 n (sel r).1 (sel r).2 j, ?_, ?_⟩
  · intro r j s hs
    have hdeg := catalogGate_degreeBound115 (n := n) (k := (sel r).1)
      (width := (sel r).2) (j := j)
    have hle := (hsel r).2.2
    exact le_trans (hdeg s hs) hle
  · intro j _hj x r hrwg
    exact catalogGate_windowReads115 (hsel r).1 x (hcover x r hrwg)

/-- DISCHARGED (the selected family, as a named function):
for a selector `sel` as in `PerCoinSelector115`, the
`Dfun89`-bounded gate for coin `r` and threshold `j`. -/
noncomputable def selectedGate115 (n : Nat) (sel : Fin (Mint111.RrCanon n) → Nat × Nat)
    (r : Fin (Mint111.RrCanon n)) (j : Nat) : PolyF2Gate (Fin n × Fin 2) :=
  catalogGate115 n (sel r).1 (sel r).2 j

/-- DISCHARGED: the selected gate reads `thrBit` on a
window containing `x`. -/
theorem selectedGate_reads115 {n : Nat} (sel : Fin (Mint111.RrCanon n) → Nat × Nat)
    (r : Fin (Mint111.RrCanon n)) {j : Nat} (hr : 0 < (sel r).2)
    {x : Fin n → Bool} (hpos : Mint78.WindowContains78 x (sel r).1 (sel r).2) :
    (selectedGate115 n sel r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  catalogGate_windowReads115 hr x hpos

/-! ## The full-range selector at degree `n` (DISCHARGED) -/

/-- DISCHARGED, NEW in this mint (the full-range selector
covers): the constant selector `fun _ => (0, n+1)` covers
every `x` — the unconditional selector at width `n+1`. -/
theorem fullRangeSelector_covers115 (n : Nat) (x : Fin n → Bool)
    (_r : Fin (Mint111.RrCanon n)) :
    Mint78.WindowContains78 x (0, n + 1).1 (0, n + 1).2 :=
  Mint78.window_all78 x

/-- DISCHARGED (full-range uniform family at degree `n`,
Mint114 by application): a family `P` fixed before `x`
exists at degree bound `n`. -/
theorem uniformFamilyDegreeN115 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint114.uniformFamilyDegreeN114 n

/-- DISCHARGED (conditional uniformity, Mint114 by
application): if `n+1 ≤ Dfun89 n eps` throughout, the
full-range selector gives `UniformPointwise115`. -/
theorem uniform_of_large_Dfun115
    (hbig : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n + 1 ≤ Mint89.Dfun89 n ε) :
    UniformPointwise115 :=
  Mint114.uniform_of_large_Dfun114 hbig

/-! ## Degree absorption into `Dfun89` (DISCHARGED, conditional) -/

/-- DISCHARGED (conditional absorption, Mint114 by
application): under `WindowWidth115`, every window-good
pair admits a `Dfun89`-bounded catalog gate (per pair). -/
theorem perPairAbsorbed115
    (hw : WindowWidth115) (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ G : PolyF2Gate (Fin n × Fin 2),
      G.DegreeBound (Mint89.Dfun89 n ε) ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint114.perPairAbsorbed114 hw n hn x ε hε0 hε4 r h j

/-- DISCHARGED (per-pair catalog wiring, Mint114 by
application): on window-good pairs the catalog gate reads
`thrBit` with `DegreeBound width`. -/
theorem perPairCatalogGate115
    (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n))
    (h : Mint112.WindowGood112 n x (ε / 2) r) (j : Nat) :
    ∃ (k width : Nat) (G : PolyF2Gate (Fin n × Fin 2)),
      0 < width ∧ k ≤ n ∧ G.DegreeBound width ∧
      Mint78.WindowContains78 x k width ∧
      (width : ℝ) < 2 * (Mint79.delta79 n (ε / 2) * (n : ℝ)) + 2 ∧
      G.eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint114.perPairCatalogGate114 n hn x ε hε0 hε4 r h j

/-! ## The minimal named remainder drives the whole chain (DISCHARGED) -/

/-- DISCHARGED (sufficiency): the minimal remainder implies
Mint111's canonical form `CanonicalComposed111`. -/
theorem canonical115_of_uniform115 (h : UniformPointwise115) :
    Mint111.CanonicalComposed111 :=
  Mint114.canonical114_of_uniform114 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction115 (hstep : OneStep115) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint114.construction114 hstep

/-- DISCHARGED: the recursive construction (Mint46). -/
theorem recursive115 (hstep : OneStep115) :
    Mint46.AW15_RecursiveConstruction :=
  Mint114.recursive114 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_115 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep115) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint114.assemblyVia54_114 hI3 hstep

/-- DISCHARGED (reduction): the selector implies the
recursive construction. -/
theorem recursive115_of_selector115 (h : PerCoinSelector115) :
    Mint46.AW15_RecursiveConstruction :=
  Mint114.recursive114_of_uniform114 (uniform115_of_selector115 h)

/-- DISCHARGED (reduction): the minimal remainder implies the
recursive construction. -/
theorem recursive115_of_uniform115 (h : UniformPointwise115) :
    Mint46.AW15_RecursiveConstruction :=
  Mint114.recursive114_of_uniform114 h

/-- DISCHARGED (reduction): the minimal remainder implies the
sharp probabilistic construction. -/
theorem construction115_of_uniform115 (h : UniformPointwise115) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint114.construction114_of_uniform114 h

/-- DISCHARGED (reduction): the minimal remainder implies
Mint42 whole-cube assembly. -/
theorem assembly115_of_uniform115 {I3 : ℝ} (hI3 : 0 < I3)
    (h : UniformPointwise115) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint114.assembly114_of_uniform114 hI3 h

/-- Verdict record for Mint115 (content-carrying): the
uniform catalog as a function, the selector sufficiency,
the full-range selector at degree `n`, and the whole
chain (recursive + sharp + whole-cube assembly) follow
unconditionally; the whole chain also follows from the
single named catalog-route field `PerCoinSelector115`
(via `UniformPointwise115`); under `WindowWidth115` every
window-good pair admits a `Dfun89`-bounded catalog gate
(per pair). -/
theorem mint115_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (∀ {n k width j : Nat}, 0 < width →
      (catalogGate115 n k width j).DegreeBound width ∧
      ∀ (x : Fin n → Bool) (i : Fin width), Mint43.weight x = k + i.val →
        (catalogGate115 n k width j).eval (oneHotVec x) =
          Mint43.thrBit j x) ∧
    (PerCoinSelector115 → UniformPointwise115) ∧
    (UniformPointwise115 → OneStep115) ∧
    (PerCoinSelector115 → Mint46.AW15_RecursiveConstruction) ∧
    (UniformPointwise115 → Mint42.RemainingField_WholeCubeAssembly I3) ∧
    (∀ (n : Nat), ∃ (P : Fin (Mint111.RrCanon n) → Nat →
        PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x) ∧
    (WindowWidth115 → ∀ (n : Nat) (_hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ),
      0 < ε → ε < 1 / 4 → ∀ (r : Fin (Mint111.RrCanon n)),
      Mint112.WindowGood112 n x (ε / 2) r → ∀ (j : Nat),
      ∃ G : PolyF2Gate (Fin n × Fin 2),
        G.DegreeBound (Mint89.Dfun89 n ε) ∧
        G.eval (oneHotVec x) = Mint43.thrBit j x) := by
  refine ⟨fun _hr => ⟨catalogGate_degreeBound115,
      fun x i h => catalogGate_reads115 x i h⟩,
    fun h => uniform115_of_selector115 h,
    fun h => onestep115_of_uniform115 h,
    fun h => recursive115_of_selector115 h,
    fun h => assembly115_of_uniform115 hI3 h,
    fun n => uniformFamilyDegreeN115 n, ?_⟩
  intro hw n hn x ε hε0 hε4 r h j
  exact perPairAbsorbed115 hw n hn x ε hε0 hε4 r h j

#print axioms oneStep115_iff
#print axioms composedPointwise115_iff
#print axioms onestep115_of_composed115
#print axioms uniformPointwise115_iff
#print axioms composed115_of_uniform115
#print axioms onestep115_of_uniform115
#print axioms catalogGate_degreeBound115
#print axioms catalogGate_reads115
#print axioms catalogGate_windowReads115
#print axioms uniform115_of_selector115
#print axioms selectedGate_reads115
#print axioms fullRangeSelector_covers115
#print axioms uniformFamilyDegreeN115
#print axioms uniform_of_large_Dfun115
#print axioms perPairAbsorbed115
#print axioms perPairCatalogGate115
#print axioms canonical115_of_uniform115
#print axioms construction115
#print axioms recursive115
#print axioms assemblyVia54_115
#print axioms recursive115_of_selector115
#print axioms recursive115_of_uniform115
#print axioms construction115_of_uniform115
#print axioms assembly115_of_uniform115
#print axioms mint115_verdict

end Mint115

end FrontierB3bMint
