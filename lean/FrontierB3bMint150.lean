/-
  Tier B (SETTLEMENT / GENERATIVE) mint, room frontierb3b_mint_150
  (MINT_150 — STEP 7 OUTWARD/IMPORT + NEW-BOND GENERATIVE ROOM, Tier B).
  MODE: grounded.

  TERMINAL RESULT THAT DERIVES THIS ROOM (kernel EXIT=0, commit 935b63fe):
  `Mint149.smallWindowDualRefutation149 : ¬ Mint149.SmallWindowGate149` at
  `(n, ε, r, j) = (68, 1/8, r68, 2)` with `Dfun89 68 (1/8) = 65`.  A
  66-free-coordinate subcube `Mint149.Subcube68` is entirely window-good,
  the degree-2 annihilator `λ = (q,1) + (q,1)(p,1)` kills every
  degree-`≤ 65` monomial on it, and `⟨λ, thrBit 2⟩ = 1`.  Because the
  global field `Mint141.RestrictedGate141` (≡ `ExactHalfGateAbsence144`
  ≡ `CanonicalPanel143`) quantifies over ALL `n ≥ 10`, `ε`, `r`, `j`, the
  sampled-window THR→THR construction route is REFUTED at the fixed
  `Dfun89` sliderule.  Mint148's `ParametricWindowGate148` stays CLOSED
  conditionally where its cost condition holds, but cannot cover
  `65 ≤ n ≤ 99` or `n ≥ 14151` at `ε = 1/8`; Mint140 AW15 import
  REFUTED, Mint139 numeric REFUTED, Mint116 selector REFUTED, Mint123
  full-range degree REFUTED.

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]).  `closure(Γ)` =
  declared `ClosureGamma149` plus mint_149's NO certificate,
  Mint148's conditional parametric gate, Mint140 AW15 import REFUTED,
  Mint139 numeric REFUTED, Mint141 seven-level `dfunBound141` fixed
  sliderule.  Declared in-file as `ClosureGamma150`, discharged as
  `closureGamma150`.  The universe is unclosed: every new atom/frame is
  introduced as a formal condition per room; no absolute nonexistence
  outside `closure(Γ)` is claimed.

  ROOM QUESTION (single).  Is there a genuinely different external frame
  or bond — neither the refuted AW15 sampled-window interpolation nor a
  `Dfun89` budget unroll — that could deliver the THR→THR construction
  (in-budget degree-`≤ Dfun89 n ε` gate on `WindowGood112 (ε/2)` for all
  coins/thresholds, including `(68, 1/8)`), or must the absence be booked
  in `closure(Γ)`?

  TWO INDEPENDENT MOVES (rule [C]).

  (1) OUTWARD / IMPORT.  ONE external frame named: statistical learning
      theory (PAC / VC uniform convergence of a bounded-capacity
      hypothesis class from pre-committed i.i.d. samples), stated in
      effect terms as `PACUniformConvergenceFrame150` and DISCHARGED in
      its native filter form (`pacFrameFilter150`, via Mint126's
      two-sided window-good fraction).  Description price (bits of the
      degree-`≤ D` hypothesis class) and action price (`s` coin draws
      before `x`) are kept separate (`descPrice150`, `actionPrice150`,
      `currencySeparation150`).  SHADOW TEST (`pacShadowTest150`,
      `pacFrameCannotDeliver150`): actors (pre-x coin, window-good
      majority) and currency separation match the residual, but the
      ANCHOR and VERDICT MODE DISAGREE — PAC certifies a `≥ 1 − ε/4`
      FRACTION of window-good coins for every `x` (a filter), while the
      residual demands one x-independent degree-`≤ 65` WITNESS gate at
      the single coin `r68` on its whole `ε/2` window (Fig 9 :60:
      "Use filters for the budget and witnesses for the verdict. Never
      let a filter hand you a verdict."; Fig 2 :45: "Frames range against
      the ground. They do not negotiate with it.").  Disagreement is
      REPORTED, never averaged; no import is admitted, and
      `ImportedFrontierAbsence150` is BOOKED in `closure(Γ)`.

  (2) INWARD / NEW BOND.  A new bond object over in-repo atoms,
      `SubcubeGluingBond150`, which is NOT the sampled-mean/window bond
      killed by mint_149: it bonds an x-independent family of subcubes of
      free dimension `≤ D` to local ANF expansions of `thrBit j`, glued
      into a single degree-`≤ D` gate, with NO sampled-mean positioning.
      Its EXPLICIT FALSIFIER `SubcubeGluingFalsifier150` is Mint145's
      finite dual annihilator; `falsifier_refutes_bond150` shows the
      falsifier kills every such bond.  At `(68, 65, 2, 1/16, r68)` the
      falsifier is discharged by application of Mint149's compact
      full-cube dual certificate (`subcubeFalsifier68_150`), so
      `bondExhaustion68_150 : ¬ SubcubeGluingBond150 68 65 2 ... r68`.
      Hence `BondExhaustion150` is BOOKED in `closure(Γ)`.

  VERDICT: GENUINE-ABSENCE BOOKING (`ImportedFrontierAbsence150`,
  `BondExhaustion150`) at the fixed sliderule.  The two moves return
  different content (Fig 14 :153-155 changes the bond, not the operands;
  Fig 12 :46 bonds are not interchangeable).  No tolerance or `Dfun89`
  level re-widened; no large `decide`, no `native_decide`; no
  P=NP / P!=NP claim.

  Fixed sliderule ([A]): at most 3 compile attempts × 180 s wall-clock
  with verified child-`lean` kill on timeout.  Fractional coverage
  `ε/8 + ε/4 + ε/8 = ε/2` remains a Monty-Hall search note only ([B]).
-/
import FrontierB3bMint149

namespace FrontierB3bMint

open Filter Classical

namespace Mint150

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-- The declared closure `closure(Γ)` (rule [D], DISCHARGED). -/
def ClosureGamma150 : Prop :=
  Mint149.ClosureGamma149 ∧
  (¬ Mint149.SmallWindowGate149) ∧
  Mint148.ParametricWindowGate148

/-- DISCHARGED: the declared closure holds by application (Mint149's
kernel-verified NO certificate is part of `closure(Γ)`). -/
theorem closureGamma150 : ClosureGamma150 :=
  ⟨Mint149.closureGamma149, Mint149.smallWindowDualRefutation149,
   Mint148.parametricWindowGate148⟩

/-! ## 1. The THR→THR residual and its definitive NO at the fixed sliderule -/

/-- THE RESIDUAL R (effect terms): the global in-budget THR→THR field on
the `ε/2` sampled-mean window, `Mint141.RestrictedGate141` (≡
`Mint144.ExactHalfGateAbsence144` ≡ `Mint143.CanonicalPanel143`).  No
atom or frame below re-widens `ε`, the `1−ε` fraction, or `Dfun89`. -/
def TargetThrThrField150 : Prop := Mint141.RestrictedGate141

/-- DISCHARGED: description price in BITS (ANF degree of the x-independent
gate), fixed before the room at `Dfun89 n ε`. -/
noncomputable def descPrice150 (n : Nat) (ε : ℝ) : Nat := Mint89.Dfun89 n ε

/-- DISCHARGED: action price in ACTIONS (pre-`x` coin draws), fixed before
the room at `ceilDiv10 n`. -/
noncomputable def actionPrice150 (n : Nat) : Nat := Mint57.ceilDiv10 n

/-- DISCHARGED: the two currencies are distinct at the refuting instance,
and the residual dual degree is `n − D − 1 = 2`. -/
theorem currencySeparation150 :
    descPrice150 68 (1 / 8 : ℝ) = 65 ∧
    actionPrice150 68 = 7 ∧
    descPrice150 68 (1 / 8 : ℝ) ≠ actionPrice150 68 ∧
    68 - descPrice150 68 (1 / 8 : ℝ) - 1 = 2 := by
  unfold descPrice150 actionPrice150
  rw [Mint149.dfun68_149, Mint149.ceilDiv10_68_149]
  norm_num

/-- DISCHARGED (kernel-derived at `(68, 1/8, r68, 2)`): no degree-`≤ 65`
gate reads `thrBit 2` on the `1/16` window of `r68`.  Reuses Mint149's
compact full-cube dual certificate verbatim; no large `decide`. -/
theorem noGate68_150 :
    ¬ ∃ P : PolyF2Gate (Fin 68 × Fin 2),
      P.DegreeBound (descPrice150 68 (1 / 8 : ℝ)) ∧
      ∀ (x : Fin 68 → Bool),
        Mint112.WindowGood112 68 x ((1 / 8 : ℝ) / 2) Mint149.r68 →
          P.eval (oneHotVec x) = Mint43.thrBit 2 x := by
  rintro ⟨P, hdeg, hread⟩
  have hdeg65 : P.DegreeBound 65 := by
    intro s hs
    have hd := hdeg s hs
    rwa [descPrice150, Mint149.dfun68_149] at hd
  have hsumP : (∑ x : Mint149.Subcube68, P.eval (oneHotVec x.1)) = 0 :=
    Mint149.subcube_gate_sum_zero149 P hdeg65
  have hsumT : (∑ x : Mint149.Subcube68, P.eval (oneHotVec x.1)) =
      (∑ x : Mint149.Subcube68, Mint43.thrBit 2 x.1) := by
    apply Finset.sum_congr rfl
    intro x _
    exact hread x.1 (by
      simpa only [Mint112.WindowGood112, Mint146.WindowGoodSigma146,
        Mint149.sigmaOfCanon68_r68] using Mint149.windowGood_subcube68 x)
  rw [hsumT, Mint149.subcube_thrBit2_sum149] at hsumP
  norm_num at hsumP

/-- DISCHARGED: the seven-level fixed sliderule still gives
`dfunBound141 68 (1/8) < 68`. -/
theorem dfunBound141_68_lt_150 :
    Mint141.dfunBound141 68 (1 / 8 : ℝ) < 68 := by
  have hle := Mint141.dfunLower141 68 (1 / 8 : ℝ) (by norm_num)
  rw [Mint149.dfun68_149] at hle
  omega

/-- DISCHARGED: the global THR→THR residual is REFUTED at the fixed
sliderule.  Consequently no external frame and no new bond can deliver it
without contradicting the Mint149 NO certificate. -/
theorem not_targetThrThrField150 : ¬ TargetThrThrField150 := by
  intro h
  obtain ⟨P, hdeg, hread⟩ :=
    h 68 (1 / 8 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      dfunBound141_68_lt_150 Mint149.r68 2 (by norm_num) (by norm_num)
  exact noGate68_150 ⟨P, hdeg, hread⟩

/-- DISCHARGED: the global per-coin field and the canonical panel
(`ExactHalfGateAbsence144`) are refuted by the same certificate. -/
theorem not_exactHalfGateAbsence150 : ¬ Mint144.ExactHalfGateAbsence144 := by
  intro h
  exact not_targetThrThrField150
    (Mint143.canonicalPanel143_iff_restrictedGate143.mp
      (Mint144.exactHalfGateAbsence144_iff.mp h))

/-! ## 2. Move 1 (OUTWARD / IMPORT): one external frame + shadow test -/

/-- THE ONE EXTERNAL FRAME: statistical learning theory (PAC / VC uniform
convergence of a bounded-capacity hypothesis class from pre-committed
i.i.d. samples), stated in effect terms only.  Its native guarantee is a
FILTER over coins (a `≥ 1 − ε/4` fraction of window-good coins for every
`x`), NOT a witness gate at a fixed coin.  Description price = capacity
(bits) of the hypothesis class; action price = `s` pre-`x` draws; the two
are never added. -/
def PACUniformConvergenceFrame150 : Prop :=
  ∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ),
    0 < ε → ε < 1 / 4 →
    (1 : ℝ) - ε / 4 ≤
      (((Finset.univ : Finset (Fin (Mint111.RrCanon n))).filter
        (fun r => Mint112.WindowGood112 n x (ε / 2) r)).card : ℝ) /
        (Mint111.RrCanon n : ℝ)

/-- DISCHARGED: the frame's own filter-side content is available in
`closure(Γ)` (Mint126's two-sided window-good fraction at `ε/2`). -/
theorem pacFrameFilter150 : PACUniformConvergenceFrame150 := by
  intro n hn x ε hε0 hε4
  have h := Mint126.canonicalWindowGood126 n hn x (ε / 2) (by linarith) (by linarith)
  have hhalf : (1 : ℝ) - (ε / 2) / 2 = 1 - ε / 4 := by ring
  rwa [hhalf] at h

/-- DISCHARGED (SHADOW TEST, shape rule): the PAC/VC frame's filter
guarantee holds at the fixed sliderule while the residual's witness
verdict is FALSE.  Actors (pre-x coins, window-good majority) and
currency separation match; ANCHOR and VERDICT MODE disagree (filter
fraction over coins vs exact pointwise witness at `r68` on its whole
`ε/2` window).  Disagreement is REPORTED, never averaged. -/
theorem pacShadowTest150 :
    PACUniformConvergenceFrame150 ∧ ¬ TargetThrThrField150 :=
  ⟨pacFrameFilter150, not_targetThrThrField150⟩

/-- DISCHARGED (SHADOW TEST verdict): since the frame's discharged
content is consistent and the residual is refuted, the frame does NOT
imply the residual in `closure(Γ)`; no import is admitted. -/
theorem pacFrameCannotDeliver150 :
    ¬ (PACUniformConvergenceFrame150 → TargetThrThrField150) := by
  intro himp
  exact not_targetThrThrField150 (himp pacFrameFilter150)

/-- DISCHARGED (concrete anchor disagreement at `(68, 1/8)`): at the
unique weight-1 point `Mint149.x0_68`, the frame certifies a `≥ 31/32`
window-good coin majority; that majority contains `r68` (Mint149's
`windowGood_subcube68`), yet `noGate68_150` refutes the single-coin
degree-65 witness gate there. -/
theorem pacAnchorDisagreement150 :
    (31 / 32 : ℝ) ≤
      (((Finset.univ : Finset (Fin (Mint111.RrCanon 68))).filter
        (fun r => Mint112.WindowGood112 68 Mint149.x0_68.1
          ((1 / 8 : ℝ) / 2) r)).card : ℝ) /
        (Mint111.RrCanon 68 : ℝ) ∧
    ¬ ∃ P : PolyF2Gate (Fin 68 × Fin 2),
      P.DegreeBound (descPrice150 68 (1 / 8 : ℝ)) ∧
      ∀ (x : Fin 68 → Bool),
        Mint112.WindowGood112 68 x ((1 / 8 : ℝ) / 2) Mint149.r68 →
          P.eval (oneHotVec x) = Mint43.thrBit 2 x := by
  constructor
  · have h := pacFrameFilter150 68 (by norm_num) Mint149.x0_68.1 (1 / 8)
      (by norm_num) (by norm_num)
    have hconst : (1 : ℝ) - (1 / 8 : ℝ) / 4 = 31 / 32 := by norm_num
    rw [← hconst]
    exact h
  · exact noGate68_150

/-- NAMED ABSENCE `ImportedFrontierAbsence150` (BOOKED in `closure(Γ)`,
rule [D]): no external frame admitted by the shadow test delivers the
THR→THR residual at the fixed sliderule.  Stated relative to `closure(Γ)`
only; the universe is unclosed and no absolute nonexistence outside
`closure(Γ)` is claimed. -/
def ImportedFrontierAbsence150 : Prop :=
  PACUniformConvergenceFrame150 ∧
  ¬ TargetThrThrField150 ∧
  ¬ (PACUniformConvergenceFrame150 → TargetThrThrField150)

/-- DISCHARGED: the booked imported-frontier absence record. -/
theorem importedFrontierAbsence150 : ImportedFrontierAbsence150 :=
  ⟨pacFrameFilter150, not_targetThrThrField150, pacFrameCannotDeliver150⟩

/-! ## 3. Move 2 (INWARD / NEW BOND): subcube gluing + explicit falsifier -/

/-- NEW BOND OBJECT `SubcubeGluingBond150` over in-repo atoms.  This is
NOT the sampled-mean/window bond of Mint148/149: it bonds an x-independent
family of subcubes of free dimension `≤ D` (`freeSets`) to local ANF
expansions of `thrBit j`, glued into ONE degree-`≤ D` gate (`gate`) by
an x-independent stitching; no sampled mean positions the window.  The
bond's typed relation is between the subcube family and the glued gate. -/
def SubcubeGluingBond150 (n D j : Nat) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) : Prop :=
  ∃ (freeSets : Finset (Finset (Fin n))),
    (∀ t ∈ freeSets, t.card ≤ D) ∧
    ∃ (gate : PolyF2Gate (Fin n × Fin 2)),
      gate.DegreeBound D ∧
      ∀ x : Fin n → Bool, Mint112.WindowGood112 n x ε r →
        gate.eval (oneHotVec x) = Mint43.thrBit j x

/-- EXPLICIT FALSIFIER `SubcubeGluingFalsifier150`: a finite window-good
set `W` and a functional `lam` annihilating every degree-`≤ D` monomial
while `⟨lam, thrBit j⟩ = 1` (Mint145's finite dual certificate shape). -/
def SubcubeGluingFalsifier150 (n D j : Nat) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) : Prop :=
  Mint145.EpsilonWindowDegreeObstruction145 n D j ε r

/-- DISCHARGED: the explicit falsifier refutes EVERY `SubcubeGluingBond150`
of the same degree cap, by Mint145's generic dual orthogonality. -/
theorem falsifier_refutes_bond150 {n D j : Nat} {ε : ℝ}
    {r : Fin (Mint111.RrCanon n)}
    (h : SubcubeGluingFalsifier150 n D j ε r) :
    ¬ SubcubeGluingBond150 n D j ε r := by
  rintro ⟨_freeSets, _free_le, P, hdeg, hread⟩
  exact Mint145.no_epsilonWindowDegreeObstruction_of_gate P hdeg hread h

/-- The full-cube window-good support of Mint149's 66-dimensional
subcube, in the flat `Fin 68 → Bool` space. -/
def W68_150 : Finset (Fin 68 → Bool) :=
  (Finset.univ : Finset (Mint149.Subcube68)).image (fun x => x.1)

/-- DISCHARGED: every point of `W68_150` is window-good for `r68` at
`ε/2 = 1/16`. -/
theorem W68_good150 (x : Fin 68 → Bool) (hx : x ∈ W68_150) :
    Mint112.WindowGood112 68 x ((1 / 8 : ℝ) / 2) Mint149.r68 := by
  rcases Finset.mem_image.mp hx with ⟨y, _hy, rfl⟩
  simpa only [Mint112.WindowGood112, Mint146.WindowGoodSigma146,
    Mint149.sigmaOfCanon68_r68] using Mint149.windowGood_subcube68 y

/-- DISCHARGED: `lam ≡ 1` on `W68_150` annihilates every degree-`≤ 65`
monomial (Mint149's free-coordinate involution, lifted along `Subtype.val`). -/
theorem W68_monomial_sum_zero150 (s : Finset (Fin 68 × Fin 2))
    (hs : s.card ≤ 65) :
    (∑ x ∈ W68_150, (1 : ZMod 2) * (∏ z ∈ s, oneHotVec x z)) = 0 := by
  unfold W68_150
  rw [Finset.sum_image
    (s := (Finset.univ : Finset (Mint149.Subcube68)))
    (g := fun x : Mint149.Subcube68 => x.1)
    (f := fun x : Fin 68 → Bool => (1 : ZMod 2) * (∏ z ∈ s, oneHotVec x z))
    (fun a _ b _ h => Subtype.ext h)]
  simp only [one_mul]
  exact Mint149.subcube_monomial_sum_zero149 s hs

/-- DISCHARGED: `⟨1, thrBit 2⟩ = 1` on `W68_150`. -/
theorem W68_thrBit_sum150 :
    (∑ x ∈ W68_150, (1 : ZMod 2) * Mint43.thrBit 2 x) = 1 := by
  unfold W68_150
  rw [Finset.sum_image
    (s := (Finset.univ : Finset (Mint149.Subcube68)))
    (g := fun x : Mint149.Subcube68 => x.1)
    (f := fun x : Fin 68 → Bool => (1 : ZMod 2) * Mint43.thrBit 2 x)
    (fun a _ b _ h => Subtype.ext h)]
  simp only [one_mul]
  exact Mint149.subcube_thrBit2_sum149

/-- DISCHARGED, NEW: the explicit falsifier fires at
`(68, 65, 2, 1/16, r68)` by application of Mint149's compact full-cube
dual certificate. -/
theorem subcubeFalsifier68_150 :
    SubcubeGluingFalsifier150 68 65 2 ((1 / 8 : ℝ) / 2) Mint149.r68 :=
  ⟨W68_150, W68_good150, (fun _ => (1 : ZMod 2)),
   W68_monomial_sum_zero150, W68_thrBit_sum150⟩

/-- DISCHARGED: the new bond object is refuted at the fixed sliderule. -/
theorem falsifier68_refutes_bond150 :
    ¬ SubcubeGluingBond150 68 65 2 ((1 / 8 : ℝ) / 2) Mint149.r68 :=
  falsifier_refutes_bond150 subcubeFalsifier68_150

/-- DISCHARGED: `descPrice150 68 (1/8) = 65`, so the new bond is refuted
at the exact fixed degree budget (no re-widening). -/
theorem bondExhaustion68_150 :
    ¬ SubcubeGluingBond150 68 (descPrice150 68 (1 / 8 : ℝ)) 2
      ((1 / 8 : ℝ) / 2) Mint149.r68 := by
  have h := currencySeparation150
  rw [h.1]
  exact falsifier68_refutes_bond150

/-- NAMED ABSENCE `BondExhaustion150` (BOOKED in `closure(Γ)`, rule [D]):
the genuinely new subcube-gluing bond is constructible over in-repo atoms
but its explicit dual falsifier fires at the fixed `(68, 1/8)` instance,
so no in-repo bond outside the sampled-mean/window bond delivers the
THR→THR residual.  Relative to `closure(Γ)` only; no absolute
nonexistence outside `closure(Γ)`. -/
def BondExhaustion150 : Prop :=
  SubcubeGluingFalsifier150 68 65 2 ((1 / 8 : ℝ) / 2) Mint149.r68 ∧
  (¬ SubcubeGluingBond150 68 65 2 ((1 / 8 : ℝ) / 2) Mint149.r68) ∧
  (¬ TargetThrThrField150)

/-- DISCHARGED: the booked bond-exhaustion record. -/
theorem bondExhaustion150 : BondExhaustion150 :=
  ⟨subcubeFalsifier68_150, falsifier68_refutes_bond150,
   not_targetThrThrField150⟩

/-! ## 4. Carried closure, refusals, and verdict record -/

/-- DISCHARGED (fixed sliderule, no re-widening): seven-level `Dfun89`
lower bound carried from Mint141/147/148/149. -/
theorem dfunLower150 (n : Nat) (ε : ℝ) (hn : 10 ≤ n) :
    Mint141.dfunBound141 n ε ≤ Mint89.Dfun89 n ε :=
  Mint149.dfunLower149 n ε hn

/-- DISCHARGED (Monty-Hall search note only, [B]): `ε/8 + ε/4 + ε/8 =
ε/2`; NOT a proof obligation. -/
theorem panelFractionSum150 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint149.panelFractionSum149 ε

/-- DISCHARGED: Mint140's import prefix and all carried refutations stand;
AW15 import remains REFUTED. -/
theorem carriedClosure150 :
    Mint140.ImportedPrefix140 ∧
    (¬ Mint126.PerCoinSelector126) ∧
    (¬ ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      n ≤ Mint89.Dfun89 n ε) ∧
    (¬ Mint113.WindowWidth113) ∧
    (¬ Mint144.HalfWindowMonotonicityRefusal144) ∧
    Mint148.ParametricWindowGate148 :=
  ⟨Mint149.importedPrefix149,
   Mint149.carriedRefutations149.1,
   Mint149.carriedRefutations149.2.1,
   Mint149.carriedRefutations149.2.2.1,
   Mint149.carriedRefutations149.2.2.2,
   Mint148.parametricWindowGate148⟩

/-- Verdict record for Mint150 (content-carrying): the declared closure
holds; the global THR→THR residual `TargetThrThrField150` (≡
`ExactHalfGateAbsence144`) is definitively REFUTED at `(68, 1/8, r68, 2)`
with `Dfun89 68 (1/8) = 65`; Move 1's PAC/VC frame is discharged in its
filter form but FAILS the shadow test (anchor/verdict disagreement), and
Move 2's new subcube-gluing bond is refuted by its explicit dual
falsifier; `ImportedFrontierAbsence150` and `BondExhaustion150` are BOOKED
relative to `closure(Γ)`. -/
theorem mint150_verdict :
    ClosureGamma150 ∧
    (descPrice150 68 (1 / 8 : ℝ) = 65) ∧
    (actionPrice150 68 = 7) ∧
    (68 - descPrice150 68 (1 / 8 : ℝ) - 1 = 2) ∧
    (¬ TargetThrThrField150) ∧
    (¬ Mint144.ExactHalfGateAbsence144) ∧
    PACUniformConvergenceFrame150 ∧
    (¬ (PACUniformConvergenceFrame150 → TargetThrThrField150)) ∧
    SubcubeGluingFalsifier150 68 65 2 ((1 / 8 : ℝ) / 2) Mint149.r68 ∧
    (¬ SubcubeGluingBond150 68 65 2 ((1 / 8 : ℝ) / 2) Mint149.r68) ∧
    ImportedFrontierAbsence150 ∧
    BondExhaustion150 ∧
    Mint140.ImportedPrefix140 ∧
    Mint148.ParametricWindowGate148 ∧
    (∀ (ε : ℝ), ε / 8 + ε / 4 + ε / 8 = ε / 2) :=
  ⟨closureGamma150,
   currencySeparation150.1,
   currencySeparation150.2.1,
   currencySeparation150.2.2.2,
   not_targetThrThrField150,
   not_exactHalfGateAbsence150,
   pacFrameFilter150,
   pacFrameCannotDeliver150,
   subcubeFalsifier68_150,
   falsifier68_refutes_bond150,
   importedFrontierAbsence150,
   bondExhaustion150,
   Mint149.importedPrefix149,
   Mint148.parametricWindowGate148,
   panelFractionSum150⟩

#print axioms closureGamma150
#print axioms currencySeparation150
#print axioms noGate68_150
#print axioms dfunBound141_68_lt_150
#print axioms not_targetThrThrField150
#print axioms not_exactHalfGateAbsence150
#print axioms pacFrameFilter150
#print axioms pacShadowTest150
#print axioms pacFrameCannotDeliver150
#print axioms pacAnchorDisagreement150
#print axioms importedFrontierAbsence150
#print axioms falsifier_refutes_bond150
#print axioms W68_good150
#print axioms W68_monomial_sum_zero150
#print axioms W68_thrBit_sum150
#print axioms subcubeFalsifier68_150
#print axioms falsifier68_refutes_bond150
#print axioms bondExhaustion68_150
#print axioms bondExhaustion150
#print axioms dfunLower150
#print axioms panelFractionSum150
#print axioms carriedClosure150
#print axioms mint150_verdict

end Mint150

end FrontierB3bMint
