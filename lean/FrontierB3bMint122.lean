/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_122
  (`LowDegreeSelector121` attack: the budget inequality — the last
  direct-AW15 analytic residue, now CLOSED by refutation):

  Mint121 refuted the literal `Dsel = s` discharge
  (`BudgetDischarged121`) at `n = 10^9`, `eps = 1/5`, and isolated
  `LowDegreeSelector121` in strictly-lower-degree form
  (`lt_s_of_lowDegree121`): any witness at `(10^9, 1/5)` must
  have `Dsel < s = 10^8`.  This mint discharges the question
  completely — the strictly-lower-degree selector does not
  exist, and `LowDegreeSelector121` itself is FALSE:

  * THE `t = 0` DEGREE LOWER BOUND (DISCHARGED, new): any gate
    that computes the sampled-weight indicator at `t = 0`
    (`1` iff `sampleWeight x σ = 0`) on every `x`, with
    `σ : Fin s → Fin n` injective, has degree `≥ s`
    (`selector_degree_ge122`).  Proof is the Mint25/Mint70
    full-cube top-coefficient argument, restricted to the
    sampled subcube: sum over `b : Fin s → Bool` of the gate
    evaluated at `oneHotVec (ext122 b)` (the extension that
    sets `b` on the sampled positions and `false` elsewhere).
    Each monomial of size `< s` misses some sampled index, so
    pairs up under the flip involution and sums to `0`
    (`mono_sum_zero_sub122`, by `Finset.sum_ninvolution`
    exactly as in `Mint25.mono_sum_zero_plain`).  Hence a gate
    of degree `< s` sums to `0` over the subcube
    (`poly_sum_zero_sub122`), while the indicator sums to `1`
    (single all-false point, `indicator_sum122`).

  * THE BUDGET IS IMPOSSIBLE (`not_lowDegree122`, DISCHARGED,
    new): `LowDegreeSelector121` at `(10^9, 1/5)` supplies
    `Dsel + swinSup120 ≤ Dfun89` with the exact selector spec;
    its `t = 0` slice must have `Dsel ≥ s = 10^8` by the lower
    bound (applied at the canonical coin
    `r = finFunctionFinEquiv (Fin.castLE ·)` whose sample map
    is the injective `castLE`), while
    `Dsel ≤ Dfun89 ≤ 7.4·10^7 < 10^8` by
    `Mint121.dfun_lt_s121`.  Contradiction.  So no selector
    family meets the budget at that point, hence
    `LowDegreeSelector121` is FALSE, and the deterministic
    x-dependent selector route over the `t`-quotient
    (Mint120's `sampleSelector120`/`uniformGate120`, which
    teams a selector of degree `Dsel` with slice degrees
    `≤ swinSup120` via `uniformPointwise120_of_selector120`)
    cannot reach `Dfun89` at large `n`.

  * CARRIED (discharged, by application to Mint121/Mint120):
    the degree accounting (`dischargedSelector_degree122`,
    `uniformGate_degree122`, `uniformGate_reads122`), the
    `Dsel = s` refutation (`not_budget_discharged122`), the
    catalog-route refutation, and the composition into the
    Mint54 chain (`uniformPointwise122_of_selector122`,
    `onestep122_of_selector122`, `recursive122_of_selector122`,
    `assembly122_of_selector122`) — the implications remain
    valid, with a refuted hypothesis.

  Verdict: REFUTED (the selector-form residue
  `LowDegreeSelector121` is false; the remaining uniformity
  field `UniformPointwise121`/`OneStep121` is not implied by
  this route and stays open on its other tracks).  No P=NP /
  P!=NP claim.
-/
import FrontierB3bMint121

namespace FrontierB3bMint

open Filter Classical

namespace Mint122

/-! ## The named fields and their aliases -/

/-- The one-step field attempted here: Mint121's `OneStep121`. -/
def OneStep122 : Prop :=
  Mint121.OneStep121

/-- DISCHARGED: `OneStep122` is definitionally
`Mint72.OneStep72 Dfun89`. -/
theorem oneStep122_iff :
    OneStep122 ↔ Mint72.OneStep72 Mint89.Dfun89 :=
  Mint121.oneStep121_iff

/-- NAMED SUB-FIELD `ComposedPointwise122` (NOT discharged):
Mint121's `ComposedPointwise121`. Retained as the original
alias field. -/
def ComposedPointwise122 : Prop :=
  Mint121.ComposedPointwise121

/-- DISCHARGED: `ComposedPointwise122` is definitionally
Mint73's composed-pointwise field at `Dfun89`. -/
theorem composedPointwise122_iff :
    ComposedPointwise122 ↔ Mint73.ComposedPointwise73 Mint89.Dfun89 :=
  Mint121.composedPointwise121_iff

/-- DISCHARGED (reduction): the composed-pointwise clause implies
the full one-step field `OneStep122`. -/
theorem onestep122_of_composed122 (h : ComposedPointwise122) :
    OneStep122 :=
  Mint121.onestep121_of_composed121 h

/-- NAMED MINIMAL SUB-FIELD `UniformPointwise122` (NOT
discharged): Mint121's `UniformPointwise121`. -/
def UniformPointwise122 : Prop :=
  Mint121.UniformPointwise121

/-- DISCHARGED: `UniformPointwise122` is definitionally
`Mint112.PointwiseOnWindow112`. -/
theorem uniformPointwise122_iff :
    UniformPointwise122 ↔ Mint112.PointwiseOnWindow112 :=
  Mint121.uniformPointwise121_iff

/-- DISCHARGED (reduction): the minimal remainder implies
`OneStep122`. -/
theorem onestep122_of_uniform122 (h : UniformPointwise122) :
    OneStep122 :=
  Mint121.onestep121_of_uniform121 h

/-- DISCHARGED (reduction): the minimal remainder implies
`ComposedPointwise122`. -/
theorem composed122_of_uniform122 (h : UniformPointwise122) :
    ComposedPointwise122 :=
  Mint121.composed121_of_uniform121 h

/-- NAMED NUMERIC SUB-FIELD `WindowWidth122` (NOT discharged):
Mint121's `WindowWidth121`. -/
def WindowWidth122 : Prop :=
  Mint121.WindowWidth121

/-- NAMED PANEL ALIAS `ProductCoin122` (NOT discharged):
Mint121's `ProductCoin121`. -/
def ProductCoin122 : Prop :=
  Mint121.ProductCoin121

/-- THE ATTEMPTED FIELD `PerCoinSelector122` (REFUTED by
Mint116, carried here). -/
def PerCoinSelector122 : Prop :=
  Mint121.PerCoinSelector121

/-- DISCHARGED (Mint116 by application): the catalog-route
per-coin selector is still FALSE. -/
theorem not_perCoinSelector122 : ¬ PerCoinSelector122 :=
  Mint121.not_perCoinSelector121

/-- THE DISCHARGED-SELECTOR BUDGET `BudgetDischarged122`:
Mint121's `BudgetDischarged121` — REFUTED (carried). -/
def BudgetDischarged122 : Prop :=
  Mint121.BudgetDischarged121

/-- DISCHARGED (Mint121 `not_budget_s121` by application):
the discharged-selector budget is still FALSE. -/
theorem not_budget_discharged122 : ¬ BudgetDischarged122 :=
  Mint121.not_budget_s121

/-- THE ATTEMPTED FIELD `LowDegreeSelector122`:
Mint121's `LowDegreeSelector121` — REFUTED below
(`not_lowDegree122`). -/
def LowDegreeSelector122 : Prop :=
  Mint121.LowDegreeSelector121

/-! ## Degree accounting (DISCHARGED, by application) -/

/-- DISCHARGED (degree accounting, Mint121 by application):
the discharged selector has degree `≤ s`. -/
theorem dischargedSelector_degree122 (n : Nat) (r : Fin (Mint111.RrCanon n))
    (t : Nat) :
    (Mint120.sampleSelector120 n r t).DegreeBound (Mint57.ceilDiv10 n) :=
  Mint121.dischargedSelector_degree121 n r t

/-- DISCHARGED (degree accounting, Mint121 by application):
the deterministic uniform gate has degree
`≤ s + swinSup120`. -/
theorem uniformGate_degree122 (n : Nat) (ε : ℝ)
    (r : Fin (Mint111.RrCanon n)) (j : Nat) :
    (Mint120.uniformGate120 n ε r j).DegreeBound
      (Mint57.ceilDiv10 n + Mint120.swinSup120 n ε) :=
  Mint121.uniformGate_degree121 n ε r j

/-- DISCHARGED (degree accounting, Mint121 by application):
the deterministic uniform gate reads `thrBit` on window-good
coins. -/
theorem uniformGate_reads122 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (r : Fin (Mint111.RrCanon n)) (j : Nat)
    (h : Mint112.WindowGood112 n x (ε / 2) r) :
    (Mint120.uniformGate120 n ε r j).eval (oneHotVec x) =
      Mint43.thrBit j x :=
  Mint121.uniformGate_reads121 n hn x ε hε0 hε4 r j h

/-- DISCHARGED (key numeric, Mint121 by application):
`Dfun89 10^9 (1/5) < 100000000`. -/
theorem dfun_lt_s122 :
    Mint89.Dfun89 1000000000 (1 / 5) < 100000000 :=
  Mint121.dfun_lt_s121

/-- DISCHARGED (key numeric, Mint121 by application):
`ceilDiv10 10^9 = 100000000`. -/
theorem s_eq_122 : Mint57.ceilDiv10 1000000000 = 100000000 :=
  Mint121.s_eq_121

/-! ## The sampled subcube (DISCHARGED, new) -/

/-- The extension of `b : Fin s → Bool` to `Fin n` along the
initial segment: `b` on positions `< s`, `false` elsewhere.
Used with the injective sample map `Fin.castLE hsle`, whose
image is exactly this initial segment. -/
def ext122 {s n : Nat} (_hsle : s ≤ n) (b : Fin s → Bool) :
    Fin n → Bool :=
  fun j => if h : j.val < s then b ⟨j.val, h⟩ else false

/-- DISCHARGED (extension agrees with `b` on the sample map):
`ext122 b (Fin.castLE hsle i) = b i`. -/
theorem ext122_castLE {s n : Nat} (hsle : s ≤ n) (b : Fin s → Bool)
    (i : Fin s) :
    ext122 hsle b (Fin.castLE hsle i) = b i := by
  unfold ext122
  have hlt : (Fin.castLE hsle i).val < s := i.isLt
  rw [dite_eq_left hlt]
  have hfun : (⟨(Fin.castLE hsle i).val, hlt⟩ : Fin s) = i := Fin.ext rfl
  rw [hfun]

/-- DISCHARGED (extension is unchanged by a flip outside the
flipped index): if `j.val ≠ i0.val` then `ext122` at `j`
does not see the flip of `b` at `i0`. -/
theorem ext122_update_ne {s n : Nat} (hsle : s ≤ n) (b : Fin s → Bool)
    (i0 : Fin s) (j : Fin n) (hj : j.val ≠ i0.val) :
    ext122 hsle (Function.update b i0 (!b i0)) j = ext122 hsle b j := by
  unfold ext122
  by_cases h : j.val < s
  · rw [dite_eq_left h, dite_eq_left h]
    have hni : (⟨j.val, h⟩ : Fin s) ≠ i0 := by
      intro hbad
      exact hj (congrArg Fin.val hbad)
    rw [Function.update_apply, ite_eq_right hni]
  · rw [dite_eq_right h, dite_eq_right h]

/-- DISCHARGED, NEW in this mint (the subcube top-coefficient
vanishing): a monomial of fewer than `s` one-hot variables
sums to `0` over the sampled subcube `ext122 ·` — some
sampled index is absent from the monomial's projection, and
the flip involution there fixes the summand while moving
every point (the Mint25 `mono_sum_zero_plain` argument,
restricted to the subcube along `Fin.castLE hsle`). -/
theorem mono_sum_zero_sub122 {s n : Nat} (hsle : s ≤ n)
    (M : Finset (Fin n × Fin 2)) (hM : M.card < s) :
    (∑ b : Fin s → Bool, ∏ p ∈ M, oneHotVec (ext122 hsle b) p) = 0 := by
  classical
  have hinj : Function.Injective (Fin.castLE hsle) := by
    intro a b h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  set proj := M.image Prod.fst with hproj
  have hprojcard : proj.card ≤ M.card := Finset.card_image_le
  set T : Finset (Fin s) :=
    Finset.univ.filter (fun i => Fin.castLE hsle i ∈ proj) with hTdef
  have hTcard : T.card ≤ M.card := by
    have hcard : T.card = (T.image (Fin.castLE hsle)).card :=
      (Finset.card_image_of_injective T hinj).symm
    have hsub : T.image (Fin.castLE hsle) ⊆ proj := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      rw [hTdef, Finset.mem_filter] at hi
      exact hi.2
    calc T.card = (T.image (Fin.castLE hsle)).card := hcard
      _ ≤ proj.card := Finset.card_le_card hsub
      _ ≤ M.card := hprojcard
  have hTne : T ≠ Finset.univ := by
    intro hbad
    have h1 : T.card = s := by
      rw [hbad, Finset.card_univ, Fintype.card_fin]
    omega
  have hstrict : T ⊂ (Finset.univ : Finset (Fin s)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTne⟩
  obtain ⟨i0, _, hi0mem⟩ := Finset.exists_of_ssubset hstrict
  have hi0 : Fin.castLE hsle i0 ∉ proj := by
    intro hbad
    apply hi0mem
    rw [hTdef]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
  have hne : ∀ p ∈ M, p.1 ≠ Fin.castLE hsle i0 := by
    intro p hp hpeq
    apply hi0
    rw [hproj]
    exact hpeq ▸ Finset.mem_image_of_mem Prod.fst hp
  have hval : ∀ p ∈ M, p.1.val ≠ i0.val := by
    intro p hp hv
    exact hne p hp (Fin.ext (by simpa using hv))
  refine Finset.sum_ninvolution (s := (Finset.univ : Finset (Fin s → Bool)))
    (f := fun b => ∏ p ∈ M, oneHotVec (ext122 hsle b) p)
    (g := fun b => Function.update b i0 (!b i0)) ?_ ?_ ?_ ?_
  · intro a
    have heq : (∏ p ∈ M, oneHotVec
          (ext122 hsle (Function.update a i0 (!a i0))) p) =
        (∏ p ∈ M, oneHotVec (ext122 hsle a) p) := by
      apply Finset.prod_congr rfl
      intro p hp
      unfold oneHotVec
      rw [ext122_update_ne hsle a i0 p.1 (hval p hp)]
    rw [heq]
    exact CharTwo.add_self_eq_zero _
  · intro a _ hga
    exact flip_ne i0 a hga
  · intro a
    exact Finset.mem_univ _
  · intro a
    exact flip_involutive i0 a

/-- DISCHARGED, NEW in this mint (a low-degree gate vanishes
in sum over the subcube): any gate of degree `< s` sums to
`0` over the sampled subcube. -/
theorem poly_sum_zero_sub122 {s n : Nat} (hsle : s ≤ n)
    (G : PolyF2Gate (Fin n × Fin 2)) {D : Nat}
    (hdeg : G.DegreeBound D) (hD : D < s) :
    (∑ b : Fin s → Bool, G.eval (oneHotVec (ext122 hsle b))) = 0 := by
  unfold PolyF2Gate.eval
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun s hs => mono_sum_zero_sub122 hsle s
    ((hdeg s hs).trans_lt hD))

/-- DISCHARGED, NEW in this mint (the `t = 0` indicator sums
to `1` over the subcube): the sampled-weight indicator at
`0` is `1` only at the all-false point. -/
theorem indicator_sum122 {s n : Nat} (hsle : s ≤ n) :
    (∑ b : Fin s → Bool,
      (if Mint46.sampleWeight (ext122 hsle b) (Fin.castLE hsle) = 0
        then (1 : ZMod 2) else 0)) = 1 := by
  classical
  have hw : ∀ (b : Fin s → Bool),
      Mint46.sampleWeight (ext122 hsle b) (Fin.castLE hsle) = Mint43.weight b := by
    intro b
    unfold Mint46.sampleWeight Mint43.weight
    apply Finset.sum_congr rfl
    intro i _
    rw [ext122_castLE]
  have hiff : ∀ (b : Fin s → Bool),
      (Mint46.sampleWeight (ext122 hsle b) (Fin.castLE hsle) = 0) ↔
        b = (fun _ : Fin s => false) := by
    intro b
    rw [hw b]
    constructor
    · intro h
      rw [Mint43.weight] at h
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Nat.zero_le (if b i then 1 else 0))] at h
      funext i
      have hi := h i (Finset.mem_univ i)
      cases hbi : b i
      · rfl
      · simp [hbi] at hi
    · intro h
      rw [h]
      simp [Mint43.weight]
  have hpt : ∀ (b : Fin s → Bool),
      (if Mint46.sampleWeight (ext122 hsle b) (Fin.castLE hsle) = 0
        then (1 : ZMod 2) else 0) =
      (if b = (fun _ : Fin s => false) then (1 : ZMod 2) else 0) := by
    intro b
    by_cases hb : b = (fun _ : Fin s => false)
    · rw [ite_eq_left ((hiff b).mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (fun h0 => hb ((hiff b).mp h0)), ite_eq_right hb]
  rw [Finset.sum_congr rfl (fun b _ => hpt b)]
  rw [Finset.sum_eq_single (fun _ : Fin s => false)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- DISCHARGED, NEW in this mint (the `t = 0` degree lower
bound): any gate computing the sampled-weight indicator at
`t = 0` on every `x` along the injective sample map
`Fin.castLE hsle` has degree `≥ s`. -/
theorem selector_degree_ge122 {s n : Nat} (hsle : s ≤ n)
    (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat) (hdeg : G.DegreeBound D)
    (hexact : ∀ (x : Fin n → Bool),
      G.eval (oneHotVec x) =
        (if Mint46.sampleWeight x (Fin.castLE hsle) = 0 then (1 : ZMod 2) else 0)) :
    s ≤ D := by
  by_contra hlt
  have hlt : D < s := by omega
  have hsum0 := poly_sum_zero_sub122 hsle G hdeg hlt
  have hsum1 : (∑ b : Fin s → Bool, G.eval (oneHotVec (ext122 hsle b))) = 1 := by
    rw [Finset.sum_congr rfl (fun b _ => hexact (ext122 hsle b))]
    exact indicator_sum122 hsle
  rw [hsum1] at hsum0
  exact zero_ne_one hsum0.symm

/-- DISCHARGED, NEW in this mint (the canonical coin with
injective sample map): for every `n`, some canonical coin has
`σOfCanon n r = Fin.castLE hsle` — the enumeration of all
samples hits the injective initial-segment sample map.  Stated
for abstract `n` so that the kernel never evaluates the numeral
`10^9 ^ 10^8` (it would exceed `LEAN_NAT_MAX_SIZE`); the
refutation below instantiates it. -/
theorem exists_castLE_coin122 {n : Nat} (hsle : Mint57.ceilDiv10 n ≤ n) :
    ∃ r : Fin (Mint111.RrCanon n),
      Mint111.σOfCanon n r = Fin.castLE hsle := by
  obtain ⟨r, hr⟩ :=
    ((finFunctionFinEquiv : (Fin (Mint57.ceilDiv10 n) → Fin n) ≃
      Fin (n ^ Mint57.ceilDiv10 n)).symm).surjective
      (Fin.castLE hsle)
  exact ⟨r, hr⟩

/-! ## The budget refutation (DISCHARGED, new) -/

/-- DISCHARGED, NEW in this mint — the selector form of the
budget is impossible: `LowDegreeSelector122` is FALSE.  At
`n = 10^9`, `eps = 1/5` any selector family meeting the exact
spec has its `t = 0` slice of degree `≥ s = 10^8` by
`selector_degree_ge122` (at the canonical coin with injective
sample map `Fin.castLE`, `exists_castLE_coin122`), while the
budget forces `Dsel ≤ Dfun89 < 10^8` by `dfun_lt_s122`. -/
theorem not_lowDegree122 : ¬ LowDegreeSelector122 := by
  classical
  intro h
  obtain ⟨Dsel, S, hbudget, hSdeg, hSeval⟩ :=
    h 1000000000 (1 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hsle : Mint57.ceilDiv10 1000000000 ≤ 1000000000 := by
    rw [s_eq_122]
    norm_num
  obtain ⟨r, hrσ⟩ := exists_castLE_coin122 hsle
  set t0 : Fin (Mint57.ceilDiv10 1000000000 + 1) :=
    ⟨0, Nat.zero_lt_succ _⟩ with ht0def
  have hdeg := hSdeg r t0
  have heval : ∀ (x : Fin 1000000000 → Bool),
      (S r t0).eval (oneHotVec x) =
        (if Mint46.sampleWeight x (Fin.castLE hsle) = 0 then (1 : ZMod 2) else 0) := by
    intro x
    have he := hSeval r t0 x
    rw [hrσ] at he
    have ht0 : t0.val = 0 := rfl
    rw [ht0] at he
    exact he
  have hge : Mint57.ceilDiv10 1000000000 ≤ Dsel :=
    selector_degree_ge122 hsle (S r t0) Dsel hdeg heval
  have hlt := dfun_lt_s122
  have hs := s_eq_122
  omega

/-! ## Composition into the Mint54 chain (DISCHARGED) -/

/-- DISCHARGED (reduction, Mint121 by application): a
low-degree selector gives `UniformPointwise122`. -/
theorem uniformPointwise122_of_selector122
    (h : LowDegreeSelector122) : UniformPointwise122 :=
  Mint121.uniformPointwise121_of_selector121 h

/-- DISCHARGED (reduction): `LowDegreeSelector122` implies
`OneStep122`. -/
theorem onestep122_of_selector122 (h : LowDegreeSelector122) :
    OneStep122 :=
  Mint121.onestep121_of_selector121 h

/-- DISCHARGED (reduction): `LowDegreeSelector122` implies
the recursive construction. -/
theorem recursive122_of_selector122 (h : LowDegreeSelector122) :
    Mint46.AW15_RecursiveConstruction :=
  Mint121.recursive121_of_selector121 h

/-- DISCHARGED (reduction): `LowDegreeSelector122` implies
Mint42 whole-cube assembly. -/
theorem assembly122_of_selector122 {I3 : ℝ} (hI3 : 0 < I3)
    (h : LowDegreeSelector122) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint121.assembly121_of_selector121 hI3 h

/-- DISCHARGED: the one-step field packages into Mint72's
`SharpProbabilisticConstruction72`. -/
theorem construction122 (hstep : OneStep122) :
    Mint72.SharpProbabilisticConstruction72 :=
  Mint121.construction121 hstep

/-- DISCHARGED: Mint42 whole-cube assembly (Mint54 chain). -/
theorem assemblyVia54_122 {I3 : ℝ} (hI3 : 0 < I3) (hstep : OneStep122) :
    Mint42.RemainingField_WholeCubeAssembly I3 :=
  Mint121.assemblyVia54_121 hI3 hstep

/-- DISCHARGED (full-range uniform family at degree `n`,
Mint121 by application). -/
theorem uniformFamilyDegreeN122 (n : Nat) :
    ∃ (P : Fin (Mint111.RrCanon n) → Nat → PolyF2Gate (Fin n × Fin 2)),
      (∀ r j, (P r j).DegreeBound n) ∧
      ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
        ∀ (r : Fin (Mint111.RrCanon n)),
          (P r j).eval (oneHotVec x) = Mint43.thrBit j x :=
  Mint121.uniformFamilyDegreeN121 n

/-- Verdict record for Mint122 (content-carrying): the budget
is impossible in every form — the literal `Dsel = s` budget
is false (`not_budget_discharged122`), the general
selector-form budget is false (`not_lowDegree122`, via the
`t = 0` degree lower bound `selector_degree_ge122` against
`dfun_lt_s122`), the catalog-route selector stays refuted —
while the degree accounting and the Mint54-chain implications
from the (refuted) selector field are carried.  The selector
route over the `t`-quotient is dead at large `n`; the
uniformity residue `UniformPointwise122` remains only on its
other (selector-free) tracks. -/
theorem mint122_verdict {I3 : ℝ} (hI3 : 0 < I3) :
    (¬ BudgetDischarged122) ∧
    (¬ LowDegreeSelector122) ∧
    (¬ PerCoinSelector122) ∧
    (∀ (n : Nat) (r : Fin (Mint111.RrCanon n)) (t : Nat),
      (Mint120.sampleSelector120 n r t).DegreeBound
        (Mint57.ceilDiv10 n)) ∧
    (∀ (n : Nat) (ε : ℝ) (r : Fin (Mint111.RrCanon n)) (j : Nat),
      (Mint120.uniformGate120 n ε r j).DegreeBound
        (Mint57.ceilDiv10 n + Mint120.swinSup120 n ε)) ∧
    (∀ {s n : Nat} (hsle : s ≤ n), ∀ (D : Nat)
      (G : PolyF2Gate (Fin n × Fin 2)), G.DegreeBound D →
      (∀ (x : Fin n → Bool), G.eval (oneHotVec x) =
        (if Mint46.sampleWeight x (Fin.castLE hsle) = 0 then (1 : ZMod 2)
          else 0)) → s ≤ D) ∧
    (LowDegreeSelector122 → UniformPointwise122) ∧
    (UniformPointwise122 → OneStep122) ∧
    (LowDegreeSelector122 → Mint46.AW15_RecursiveConstruction) ∧
    (LowDegreeSelector122 → Mint42.RemainingField_WholeCubeAssembly I3) := by
  refine ⟨not_budget_discharged122, not_lowDegree122,
    not_perCoinSelector122,
    fun n r t => dischargedSelector_degree122 n r t,
    fun n ε r j => uniformGate_degree122 n ε r j,
    fun {_ _} hsle D G hdeg hexact => selector_degree_ge122 hsle G D hdeg hexact,
    fun h => uniformPointwise122_of_selector122 h,
    fun h => onestep122_of_uniform122 h,
    fun h => recursive122_of_selector122 h,
    fun h => assembly122_of_selector122 hI3 h⟩

#print axioms oneStep122_iff
#print axioms composedPointwise122_iff
#print axioms onestep122_of_composed122
#print axioms uniformPointwise122_iff
#print axioms onestep122_of_uniform122
#print axioms not_perCoinSelector122
#print axioms not_budget_discharged122
#print axioms dischargedSelector_degree122
#print axioms uniformGate_degree122
#print axioms uniformGate_reads122
#print axioms dfun_lt_s122
#print axioms s_eq_122
#print axioms ext122_castLE
#print axioms ext122_update_ne
#print axioms mono_sum_zero_sub122
#print axioms poly_sum_zero_sub122
#print axioms indicator_sum122
#print axioms selector_degree_ge122
#print axioms exists_castLE_coin122
#print axioms not_lowDegree122
#print axioms uniformPointwise122_of_selector122
#print axioms onestep122_of_selector122
#print axioms recursive122_of_selector122
#print axioms assembly122_of_selector122
#print axioms construction122
#print axioms assemblyVia54_122
#print axioms uniformFamilyDegreeN122
#print axioms mint122_verdict

end Mint122

end FrontierB3bMint
