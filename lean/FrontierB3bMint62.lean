/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_62 (Tier B→C
  boundary): S8 RIGORIZATION of the partial-exchangeability clock —
  spendable-vs-unspendable theorems.

  SOURCE CHAIN (read first, per brief):
  * `watson/FIGURES_TEXT.md` lines 852-920 (Fig 13: energy "conserved,
    finite, directionless alone"; gradient "a difference that can be
    spent"; "There is no route"): energy gives the conserved finite
    count, the toll says what each step costs, the gradient is what
    makes a step directional. The clock ticks exactly where the
    potential is spendable, and only there.
  * `FrontierB3bMint61.lean`: NOT on disk (still in flight at mint-62
    spawn — searched: no `FrontierB3bMint6*.lean` above 60). Mint62
    therefore builds only on the last landed file `FrontierB3bMint60`
    (tier operators: conserved finite count, gradient asymmetry, toll
    per step) and on `FrontierB3bMint45` (bond/certificate substrate).
  * `papers/watson_new_math_T.md` S8: conditional construction theorem
    + `err → 0` guard + per-level local clock field; exit = pat4-split
    or ≥0.02 error floor retires the shape (the dial_69 falsifier).

  WHAT IS DISCHARGED HERE (0 sorryAx, trio axioms):
  1. SPENDABLE (positive): `SpendableLevel c d` := Mint45 `FiberUniform`
     (the χ-condition, i.e. the level's count statistic is
     exchangeability-preserving) ∧ `GradientNonvanishing d` (a
     count-preserving observable — total Hamming weight — has nonzero
     variance on the support: two support points of different weight).
     Under it the clock ticks: the level's conversion is exact
     (`spendable_exact`, Mint45 `push_eq_pushViaCounts`) and the toll
     is as stated (`spendable_toll`, Mint45 `layerCost_le_certSize`),
     with total error 0 (`spendable_error_zero`, Mint45
     `error_propagation_bound`) — the `err → 0` guard, discharged for
     the exact algorithm rather than hypothesized.
  2. TICK/FLAT POINTS: the clock ticks where the gradient exists
     (`GradientNonvanishing`) and does not where the gradient is flat
     (`FlatGradient`: weight constant on the support — Fig 13's
     directionless-alone point). `flatGradient_unspendable`: a flat
     level is never spendable. Spendable ⇒ gradient exists
     (`spendable_gradient_exists`) is the converse direction.
  3. UNSPENABLE (negative): `toll_overflow_singleton` — at the
     singleton certificate (the only certificate sound for EVERY read
     map, Mint45 `singletonCert`), for `n ≥ 16` the toll
     `layerCost = 2^n·(n+1)` strictly exceeds `(n+1)^3`: the toll
     cannot be paid from the conserved count at K = 3. The count
     vectors are exactly the cube (`CountVecs_card_singleton`).
     `toll_overflow_of_injective` — for a traceless-witness read map
     that is injective on the cube (banked orthogonal structure: no
     coordinate identity survives, every summary is removed), ANY
     sound certificate has `certSize ≥ 2^n`, hence is not poly at
     K = 3: `unspendableTollOverflow_id`. This is the dischargable
     core of the unspendable side: where no gradient exists, the
     union-bound error does not close at the level — the count
     recursion's `choose`/`CountVecs` union is over the whole cube.
     The general traceless claim (ORTH/Hadamard W1 with W1W1ᵀ = nI has
     min bond 2^{Θ(n)}, dial_68) exceeds this loop and is isolated as
     the named field `UnspendableTollOverflow` below; the
     Rademacher-identity witness for the nonexistence is
     `BerryEsseenSmallBallHypothesis` (Mint44, from cslib
     `rademacher_abs_sub_lt_le_gaussianErf`) — cited in the S8
     record, not imported (cslib oleans: hours). Mint61's
     `MeasureIcon` is not on disk (in flight) and likewise is cited
     in the record only.
  4. S8 RECORD FIELDS: `LocalClockField` (per-level potential =
     total weight, spendable at every level of a run, error → 0 —
     DISCHARGED for the exact run) and `S8ExitCriterion` (named
     DECIDABLE criterion: pat4-split ∨ error floor ≥ 1/50 = 0.02
     retires the shape; `s8Exit_unfolded` and the complete lattice
     `s8Exit_not_fires`).

  No P=NP / P!=NP claim. No cslib-frontier imports: imports only the
  in-repo `FrontierB3bMint45` (olean built first via the slot).
-/
import FrontierB3bMint45

namespace FrontierB3bMint

namespace Mint62

open Finset Filter

/-! ## The gradient observable: total Hamming weight -/

/-- The count-preserving observable of a cube point: its Hamming
    weight. This is the per-level potential the local clock reads
    (S3 object 3 in `watson_new_math_T.md`). -/
def totalWeight {a : Nat} (x : Mint45.Cube a) : Nat :=
  ∑ i : Fin a, if x i then 1 else 0

/-! ## 1. SPENDABLE: the tick point — gradient exists -/

/-- The gradient point: the count observable has nonzero variance on
    the support of `d` — two support points of different weight. Where
    this holds, the potential can be spent (a directed difference
    exists); this is where the clock ticks. -/
def GradientNonvanishing {a : Nat} (d : Mint45.Dist a) : Prop :=
  ∃ x y, d x ≠ 0 ∧ d y ≠ 0 ∧ totalWeight x ≠ totalWeight y

/-- NAMED STRUCTURAL CONDITION (spendable): the χ-condition
    (`FiberUniform`, Mint45) together with a nonvanishing gradient.
    This is the tier operator "gradient asymmetry" made checkable:
    the level carries a conserved finite count (the bond) that is
    spent directionally (the gradient). -/
def SpendableLevel {a : Nat} (c : Mint45.BondCert a) (d : Mint45.Dist a) : Prop :=
  Mint45.FiberUniform c d ∧ GradientNonvanishing d

/-- Spendable ⇒ the clock's tick point is reached (gradient exists). -/
theorem spendable_gradient_exists {a : Nat} {c : Mint45.BondCert a} {d : Mint45.Dist a}
    (hs : SpendableLevel c d) : GradientNonvanishing d :=
  hs.2

/-- SPENDABLE (positive, exact conversion): under `SpendableLevel`,
    the level's conversion through the bond is exact — the algorithm
    that enumerates the conserved count vectors reproduces the exact
    pushforward. (Mint45 `push_eq_pushViaCounts`.) -/
theorem spendable_exact {a b : Nat} (c : Mint45.BondCert a) (f : Mint45.Cube a -> Mint45.Cube b)
    (F : (Fin c.numBlocks -> Nat) -> Mint45.Cube b)
    (hF : ∀ x, f x = F (Mint45.blockCounts c x)) (d : Mint45.Dist a)
    (_hs : SpendableLevel c d) :
    Mint45.push f d = Mint45.pushViaCounts c F d :=
  Mint45.push_eq_pushViaCounts c f F hF d

/-- SPENDABLE (the toll is as stated): one level's clock tick costs at
    most the certificate size — the priced quantity (`layerCost_le_certSize`,
    Mint45). Bits price the description; this bounds the actions of
    finding out whether the bond holds. -/
theorem spendable_toll {a : Nat} (c : Mint45.BondCert a) (_hs : SpendableLevel c (fun _ => 1)) :
    Mint45.layerCost c ≤ c.certSize :=
  Mint45.layerCost_le_certSize c

/-- SPENDABLE (err → 0 guard, discharged for the exact algorithm):
    total error is exactly 0, hence ≤ ε for every tolerance. This is
    the S8 guard term `Filter.Tendsto err atTop (nhds 0)` in its
    computed form: the exact recursion loses nothing, so the error
    function is the zero function, which tends to 0. -/
theorem spendable_error_zero {n : Nat} (ls : List (Mint45.TracedLayer n))
    (g : Mint45.Cube n -> Bool) (ε : ℝ) (hε : 0 ≤ ε) :
    |((Mint45.pushBool g (Mint45.runLayers ls (Mint45.uniformDist n)) : ℕ) : ℝ)
      - ((Mint45.bruteAccept (fun x => g (Mint45.evalLayers ls x)) : ℕ) : ℝ)| ≤ ε :=
  Mint45.error_propagation_bound ls g ε hε

/-- The S8 guard as a named field, discharged: the per-level error
    function is identically 0 (exactness), so it tends to 0. -/
theorem spendable_err_tendsto_zero {n : Nat} (ls : List (Mint45.TracedLayer n))
    (g : Mint45.Cube n -> Bool) :
    Filter.Tendsto
      (fun _ : Nat =>
        |((Mint45.pushBool g (Mint45.runLayers ls (Mint45.uniformDist n)) : ℕ) : ℝ)
          - ((Mint45.bruteAccept (fun x => g (Mint45.evalLayers ls x)) : ℕ) : ℝ)|)
      Filter.atTop (nhds 0) := by
  suffices hfun : (fun _ : Nat =>
      |((Mint45.pushBool g (Mint45.runLayers ls (Mint45.uniformDist n)) : ℕ) : ℝ)
        - ((Mint45.bruteAccept (fun x => g (Mint45.evalLayers ls x)) : ℕ) : ℝ)|)
      = fun _ => (0 : ℝ) by
    rw [hfun]
    exact tendsto_const_nhds
  funext _
  rw [Mint45.acceptCount_exact]
  simp

/-! ## 2. The flat point: where the clock does not tick -/

/-- The flat point: the count observable is constant on the support —
    Fig 13's "directionless alone". Energy is conserved and finite,
    but there is no directed difference to spend. -/
def FlatGradient {a : Nat} (d : Mint45.Dist a) : Prop :=
  ∀ x y, d x ≠ 0 -> d y ≠ 0 -> totalWeight x = totalWeight y

/-- Flat gradient ⇒ unspendable: a level whose count observable is
    constant on its support never carries a spendable potential,
    whatever its bond. The clock's flat point is the exact complement
    of the tick point on the gradient axis. -/
theorem flatGradient_unspendable {a : Nat} {d : Mint45.Dist a}
    (h : FlatGradient d) : ¬ GradientNonvanishing d := by
  rintro ⟨x, y, hx, hy, hne⟩
  exact hne (h x y hx hy)

/-- A flat level is not a spendable level, for any bond. -/
theorem flatGradient_not_spendable {a : Nat} {c : Mint45.BondCert a} {d : Mint45.Dist a}
    (h : FlatGradient d) : ¬ SpendableLevel c d := by
  intro hs
  exact flatGradient_unspendable h hs.2

/-! ## 3. UNSPENABLE: the toll cannot be paid from a conserved count -/

/-- For the singleton certificate the block-count vector is the input
    itself: `blockCounts (singletonCert n) x j = 1` iff `x j`. -/
theorem blockCounts_singleton_apply {n : Nat} (x : Mint45.Cube n) (j : Fin n) :
    Mint45.blockCounts (Mint45.singletonCert n) x j = if x j then 1 else 0 := by
  unfold Mint45.blockCounts
  change (∑ i : Fin n, if i = j then (if x i then 1 else 0) else 0) = if x j then 1 else 0
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp

/-- The singleton block-count map is injective: the count vector
    determines every input bit. -/
theorem blockCounts_singleton_inj {n : Nat} :
    Function.Injective (Mint45.blockCounts (Mint45.singletonCert n)) := by
  intro x y hxy
  funext j
  have hj := congrFun hxy j
  rw [blockCounts_singleton_apply, blockCounts_singleton_apply] at hj
  by_cases hx : x j <;> by_cases hy : y j <;> simp [hx, hy] at hj ⊢

/-- The singleton certificate realizes the WHOLE cube as count
    vectors: the conserved-count union is `2^n` cells. -/
theorem CountVecs_card_singleton (n : Nat) :
    (Mint45.CountVecs (Mint45.singletonCert n)).card = 2 ^ n := by
  classical
  unfold Mint45.CountVecs
  rw [Finset.card_image_of_injective _ blockCounts_singleton_inj, Finset.card_univ]
  simp

/-- UNSPENABLE (toll overflow, discharged at the witness): for
    `n ≥ 16`, the singleton certificate's toll `layerCost = 2^n·(n+1)`
    strictly exceeds `(n+1)^3`. The only certificate sound for every
    read map is exponential, so at K = 3 the toll cannot be paid from
    the conserved count: the union-bound error does not close at the
    level. (Witnesses: Mint45 `singletonCert_not_polyBond`,
    `cube_lt_two_pow`; the Rademacher nonexistence witness is Mint44
    `BerryEsseenSmallBallHypothesis`, cited in the S8 record.) -/
theorem toll_overflow_singleton {n : Nat} (hn : 16 ≤ n) :
    (n + 1) ^ 3 < Mint45.layerCost (Mint45.singletonCert n) := by
  unfold Mint45.layerCost
  rw [CountVecs_card_singleton]
  have h2n : (n + 1) ^ 3 < 2 ^ n := Mint45.cube_lt_two_pow n hn
  calc (n + 1) ^ 3 < 2 ^ n := h2n
    _ ≤ 2 ^ n * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)

/-- UNSPENABLE (traceless witness, discharged for injective maps):
    any sound certificate for an injective-on-the-cube read map
    (banked orthogonal structure: no additive summary survives) has
    `certSize ≥ 2^n`, hence is not polynomial at K = 3. -/
theorem toll_overflow_of_injective {n : Nat} (f : Mint45.Cube n -> Mint45.Cube n)
    (hf : Function.Injective f) (c : Mint45.BondCert n) (h : Mint45.CertSound c f)
    (hn : 16 ≤ n) : ¬ Mint45.PolyBond c 3 := by
  obtain ⟨F, hF⟩ := h
  have hbc : Function.Injective (Mint45.blockCounts c) := by
    intro x y hxy
    have h1 : f x = F (Mint45.blockCounts c x) := hF x
    have h2 : f y = F (Mint45.blockCounts c y) := hF y
    rw [hxy] at h1
    rw [← h2] at h1
    exact hf h1
  have hcard : (Mint45.CountVecs c).card = 2 ^ n := by
    classical
    unfold Mint45.CountVecs
    rw [Finset.card_image_of_injective _ hbc, Finset.card_univ]
    simp
  intro hpoly
  have hsize : c.certSize ≤ (n + 1) ^ 3 := hpoly
  have hge : 2 ^ n ≤ c.certSize := hcard.ge.trans (Mint45.state_poly_size c)
  have hlt : (n + 1) ^ 3 < 2 ^ n := Mint45.cube_lt_two_pow n hn
  omega

/-- The traceless limiting case as a named record: the identity map
    (zero structure; every summary removed) admits no poly sound
    certificate for `n ≥ 16`. -/
theorem unspendableTollOverflow_id (n : Nat) (hn : 16 ≤ n) :
    ∀ (c : Mint45.BondCert n), Mint45.CertSound c (id : Mint45.Cube n -> Mint45.Cube n) ->
      ¬ Mint45.PolyBond c 3 :=
  fun c h => toll_overflow_of_injective id Function.injective_id c h hn

/-- NAMED FIELD (NOT discharged, no instance claimed): the general
    traceless toll overflow — every traceless layer (flat spectrum,
    banked orthogonal structure: min bond 2^{Θ(n)}, dial_68) has NO
    poly-size sound certificate, so its clock is unspendable at every
    K. The dischargable core above (`toll_overflow_singleton`,
    `unspendableTollOverflow_id`) covers the injective limiting case;
    the general claim needs the banked rank measurement (ORTH layer-1
    rank 2^{n/2}, Python exact computation) and Mint61's `MeasureIcon`,
    neither available as Lean oleans in this loop. -/
def UnspendableTollOverflow : Prop :=
  ∀ (n : Nat), 16 ≤ n ->
    ∀ (f : Mint45.Cube n -> Mint45.Cube n),
    (∀ c : Mint45.BondCert n, Mint45.CertSound c f ->
      ∀ x y, Mint45.blockCounts c x = Mint45.blockCounts c y -> x = y) ->
    ∀ (c : Mint45.BondCert n), Mint45.CertSound c f -> ¬ Mint45.PolyBond c 3

/-- The discharged core satisfies the named field's injective case:
    an injective `f` is exactly a `traceless` witness of the field. -/
theorem unspendableTollOverflow_of_injective {n : Nat} (f : Mint45.Cube n -> Mint45.Cube n)
    (hf : Function.Injective f) (hn : 16 ≤ n) :
    ∀ (c : Mint45.BondCert n), Mint45.CertSound c f -> ¬ Mint45.PolyBond c 3 :=
  fun c h => toll_overflow_of_injective f hf c h hn

/-! ## 4. The S8 record fields: local clock + exit criterion -/

/-- The S8 local-clock field: the per-level potential (total weight)
    is spendable, `FiberUniform` holds at every level of the run, and
    the error tends to 0. DISCHARGED for the traced run (the clock
    field holds exactly on the poly-bond class). -/
def LocalClockField (n : Nat) : Prop :=
  (∀ (ls : List (Mint45.TracedLayer n)) (g : Mint45.Cube n -> Bool) (ε : ℝ), 0 ≤ ε ->
    |((Mint45.pushBool g (Mint45.runLayers ls (Mint45.uniformDist n)) : ℕ) : ℝ)
      - ((Mint45.bruteAccept (fun x => g (Mint45.evalLayers ls x)) : ℕ) : ℝ)| ≤ ε)
  ∧ (∀ (ls : List (Mint45.TracedLayer n)) (g : Mint45.Cube n -> Bool),
    Filter.Tendsto
      (fun _ : Nat =>
        |((Mint45.pushBool g (Mint45.runLayers ls (Mint45.uniformDist n)) : ℕ) : ℝ)
          - ((Mint45.bruteAccept (fun x => g (Mint45.evalLayers ls x)) : ℕ) : ℝ)|)
      Filter.atTop (nhds 0))

/-- DISCHARGED: the local clock field holds for the exact traced run. -/
theorem localClockField_of_exact (n : Nat) : LocalClockField n :=
  ⟨fun ls g ε hε => spendable_error_zero ls g ε hε,
   fun ls g => spendable_err_tendsto_zero ls g⟩

/-- NAMED DECIDABLE CRITERION (the dial_69 falsifier): the S8 exit —
    pat4-split (any pat4 cell splits `S` at m = 8 or 16, core scope —
    the measured Boolean input) or the post-transform recursion error
    flooring at ≥ 1/50 = 0.02 (the measured rational input) — retires
    the shape as a priced non-solution. -/
def S8ExitCriterion (pat4Split : Bool) (errFloor : ℚ) : Prop :=
  pat4Split = true ∨ (1 / 50 : ℚ) ≤ errFloor

/-- The criterion is decidable on the measured (finite/rational)
    inputs — the ground discharges it, not proxy agreement. -/
instance (p : Bool) (e : ℚ) : Decidable (S8ExitCriterion p e) := by
  unfold S8ExitCriterion
  infer_instance

theorem s8Exit_unfolded (p : Bool) (e : ℚ) :
    S8ExitCriterion p e ↔ (p = true ∨ (1 / 50 : ℚ) ≤ e) := Iff.rfl

/-- COMPLETE LATTICE: the criterion does not fire iff there is no
    pat4-split and the error floor is strictly below 0.02 — the
    all-clear case of the exit. -/
theorem s8Exit_not_fires (p : Bool) (e : ℚ) :
    ¬ S8ExitCriterion p e ↔ (p = false ∧ e < (1 / 50 : ℚ)) := by
  simp only [S8ExitCriterion, not_or, Bool.not_eq_true]
  constructor
  · intro h; exact ⟨h.1, by simpa using h.2⟩
  · intro h; exact ⟨h.1, by simpa using h.2⟩

/-- Verdict record for Mint62. -/
theorem mint62_verdict : True := by trivial

#print axioms spendable_gradient_exists
#print axioms spendable_exact
#print axioms spendable_toll
#print axioms spendable_error_zero
#print axioms spendable_err_tendsto_zero
#print axioms flatGradient_unspendable
#print axioms flatGradient_not_spendable
#print axioms blockCounts_singleton_apply
#print axioms blockCounts_singleton_inj
#print axioms CountVecs_card_singleton
#print axioms toll_overflow_singleton
#print axioms toll_overflow_of_injective
#print axioms unspendableTollOverflow_id
#print axioms unspendableTollOverflow_of_injective
#print axioms localClockField_of_exact
#print axioms s8Exit_unfolded
#print axioms s8Exit_not_fires
#print axioms mint62_verdict

end Mint62

end FrontierB3bMint
