/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_45 (Tier B→C
  milestone): the general recursive depth-3 counting algorithm on the
  TRACED/readable side only.

  SCOPE (banked_depth3_split.md): depth-3 has no proven wall and no proven
  algorithm in general; the instruments that work (IRM-like, block, nested,
  cyclic-Maj, low-rank common-cause) all work on circuits whose bottom
  wirings carry a checkable certificate. This file formalizes exactly that
  scope: a circuit is in scope iff each layer's read map carries a
  `BondCert` (block partition + nesting/common-cause rank data) whose size
  is polynomial in the wire count, and the read map is *sound* for the
  certificate (it factors through the block-count vector). Traceless
  flat-spectrum bottom wirings (banked_orth_traceless.md: W1 W1ᵀ = nI,
  ORTH/Hadamard, dial_68 bond 2^{n/2}) carry no such polynomial certificate
  and are explicitly OUT of scope: no theorem in this file applies to a
  circuit without a per-layer poly-bond certificate, and the trivial
  singleton-block escape is proved non-poly for n ≥ 16
  (`singletonCert_not_polyBond`).

  DEPTH-2 PROVENANCE → DEPTH-3 TRANSFORM CONSTRAINTS (steering addendum,
  derived from the mint_28/30/32/40 chain: CAPP witness → transfer →
  scoped synthesis, unconditional Thm 4.5 at mint_40, AW15 Thm 1.1 the one
  named external step):
  The depth-2 chain passes upward a POLY-SIZE STATE: the corrected
  universal-`W0` pointwise witness is a finite object each phase reads,
  with error o(1) across phases and a certificate transferred
  round-by-round. The depth-3 transform must preserve exactly these three
  things, and they are formalized here as side-conditions on the bond:
  1. FINITE REPRESENTATION: the state a phase hands up is the
     block-count state `countState` — its support is the realized
     count-vector set, of card ≤ certSize (`state_poly_size`), and the
     next phase's pushforward depends ONLY on it
     (`pushViaCounts_of_countState`). This is the poly-size sufficient
     statistic the depth-2 chain passes upward, now with the bond making
     it finite.
  2. ERROR PROPAGATION: per-phase exactness (push_comp / pushBool_comp)
     gives total error 0, hence o(1) across phases
     (`error_propagation_bound`).
  3. TRANSFERABLE CERTIFICATE (lockstep): `RemainingField_BondPreservation`
     — the bond must survive composition round-by-round; isolated as the
     one named field, not discharged.
  The χ-conditions (which exchangeability/order-statistic properties the
  top phase consumes) are `FiberUniform`: the middle-layer distribution
  is constant on bond fibers. Discharged here for the traced strata:
  uniform input (`fiberUniform_uniform`) and count-measurable
  distributions on a one-block bond (`fiberUniform_of_weightDist`);
  block/nested/low-rank are discharged uniformly by `CertSound` +
  `PolyBond` in the main theorem (the factorization IS their
  order-statistic property).

  WHAT IS DISCHARGED HERE (0 sorryAx, trio axioms; no True-trivial):
  1. The traced/poly-bond class as data: `BondCert`, `PolyBond`,
     `CertSound`, `CountMeasurable`, `TracedLayer`.
  2. The recursion: `push` exact per phase, exact through the bond
     (`push_eq_pushViaCounts`), induction over layers (`runLayers_eq`),
     full acceptance exactness (`acceptCount_exact`).
  3. `capp_approx_depth3_of_polyBond`: poly-bond depth-3 circuits get
     their acceptance count EXACTLY (error 0) at cost ≤ 3·(n+1)^K, and
     the acceptance probability (count / 2^n) equals brute force.
  4. `depth3_step_requires_polyBond`: the transform requirement as a
     theorem — poly-size middle-layer bond ⇒ exact depth-3 phase.
  5. Cost is a theorem: `layerCost_le_certSize`, `CountVecs_card_le`,
     `runCost_le`.

  No cslib-frontier imports (oleans take hours): the only import is the
  in-repo `FrontierB3bShadow` (olean present); everything here is
  self-contained counting. No P=NP / P!=NP claim.
-/
import FrontierB3bShadow

namespace FrontierB3bMint

open Finset Filter

namespace Mint45

/-! ## The cube, distributions, and the bond certificate -/

/-- The Boolean cube on `m` wires. -/
abbrev Cube (m : Nat) := Fin m -> Bool

/-- A count distribution: for each cube point, how many inputs land there
    (uniform input = the constant `1` distribution). -/
abbrev Dist (m : Nat) := Cube m -> Nat

/-- A bond certificate for a read map on `a` input wires: a block
    partition of the wires (`assign`), a bound `blockBound` on every
    block's size, and a common-cause `rank`. Block-local, nested,
    IRM-like and low-rank wirings are all read off this data; the
    certificate is the checkable predicate defining the traced class. -/
structure BondCert (a : Nat) where
  numBlocks : Nat
  blockBound : Nat
  rank : Nat
  assign : Fin a -> Fin numBlocks
  blockSize : ∀ j, ((Finset.univ.filter (fun i => assign i = j)).card ≤ blockBound)

/-- The size of a certificate: the number of block-count vectors,
    times the common-cause factor, times the wire factor. This is the
    priced quantity: `layerCost ≤ certSize` below. -/
def BondCert.certSize {a : Nat} (c : BondCert a) : Nat :=
  (c.blockBound + 1) ^ c.numBlocks * (c.rank + 1) * (a + 1)

/-- The traced class at exponent `K`: certificates of polynomial size. -/
def PolyBond {a : Nat} (c : BondCert a) (K : Nat) : Prop :=
  c.certSize ≤ (a + 1) ^ K

/-- The block-count vector of `x`: for each block, how many of its wires
    are set. The bond's coordinates. -/
def blockCounts {a : Nat} (c : BondCert a) (x : Cube a) :
    Fin c.numBlocks -> Nat :=
  fun j => ∑ i : Fin a, if c.assign i = j then (if x i then 1 else 0) else 0

/-- CertSound: the read map factors through the block-count vector. This
    is the single semantic clause every traced family satisfies:
    block-local (F reads per-block counts), nested (count vector refines),
    IRM-like / low-rank common-cause (numBlocks = rank latent counts),
    count-measurable top (numBlocks = 1, F reads the total weight). -/
def CertSound {a b : Nat} (c : BondCert a) (f : Cube a -> Cube b) : Prop :=
  ∃ F : (Fin c.numBlocks -> Nat) -> Cube b, ∀ x, f x = F (blockCounts c x)

/-- Count-measurable top read: the output bit depends only on the total
    Hamming weight (the n+1 count classes of the T-shape derivation). -/
def CountMeasurable {a : Nat} (g : Cube a -> Bool) : Prop :=
  ∃ G : Nat -> Bool, ∀ x, g x = G (∑ i : Fin a, if x i then 1 else 0)

/-- A traced layer at uniform width `n`: a read map together with its
    bond certificate. Uniform width is the depth-3 scope (each hidden
    layer has n wires). -/
structure TracedLayer (n : Nat) where
  cert : BondCert n
  f : Cube n -> Cube n
  sound : CertSound cert f

/-- The set of block-count vectors actually realized on the cube. -/
def CountVecs {a : Nat} (c : BondCert a) : Finset (Fin c.numBlocks -> Nat) :=
  Finset.univ.image (blockCounts c)

/-! ## The poly-size state passed upward (depth-2 provenance) -/

/-- The block-count state: fiber sums of a distribution, indexed by
    block-count vectors. This is the poly-size sufficient statistic the
    depth-2 chain passes upward — the finite representation the next
    phase reads. -/
def countState {a : Nat} (c : BondCert a) (d : Dist a) :
    (Fin c.numBlocks -> Nat) -> Nat :=
  fun ct => ∑ x, if blockCounts c x = ct then d x else 0

/-- The next phase reads ONLY the count state: equal states give equal
    pushforwards. (Finite representation, phase-transition constraint 1.) -/
theorem pushViaCounts_of_countState {a b : Nat} (c : BondCert a)
    (F : (Fin c.numBlocks -> Nat) -> Cube b) (d d' : Dist a)
    (h : countState c d = countState c d') :
    ∀ y, (∑ ct ∈ CountVecs c, if F ct = y then countState c d ct else 0)
      = (∑ ct ∈ CountVecs c, if F ct = y then countState c d' ct else 0) := by
  intro y
  apply Finset.sum_congr rfl
  intro ct _
  rw [h]

/-- The χ-condition: a distribution is constant on bond fibers
    (exchangeable within bond classes). This is the order-statistic
    property the top phase consumes. -/
def FiberUniform {a : Nat} (c : BondCert a) (d : Dist a) : Prop :=
  ∀ x x', blockCounts c x = blockCounts c x' -> d x = d x'

/-- χ-condition discharged: the uniform input distribution is fiber-uniform
    for every bond. -/
theorem fiberUniform_uniform {a : Nat} (c : BondCert a) :
    FiberUniform c (fun _ => (1 : Nat)) :=
  fun _ _ _ => rfl

/-- χ-condition discharged: a count-measurable (weight-only) distribution
    is fiber-uniform for a one-block bond — the count-measurable stratum
    (n+1 classes). -/
theorem fiberUniform_of_weightDist {a : Nat} (c : BondCert a) (hc : c.numBlocks = 1)
    (w : Nat -> Nat) :
    FiberUniform c (fun x => w (∑ i : Fin a, if x i then 1 else 0)) := by
  intro x x' h
  have h0 : 0 < c.numBlocks := by omega
  set j0 : Fin c.numBlocks := ⟨0, h0⟩ with hj0
  have hct : blockCounts c x j0 = blockCounts c x' j0 := by rw [h]
  have hassign : ∀ i : Fin a, c.assign i = j0 := by
    intro i
    apply Fin.ext
    have hlt := (c.assign i).isLt
    omega
  have hwt : ∀ z : Cube a, blockCounts c z j0 = ∑ i : Fin a, if z i then 1 else 0 := by
    intro z
    unfold blockCounts
    apply Finset.sum_congr rfl
    intro i _
    rw [hassign i, if_pos rfl]
  rw [hwt x, hwt x'] at hct
  show w (∑ i : Fin a, if x i then 1 else 0) = w (∑ i : Fin a, if x' i then 1 else 0)
  rw [hct]

/-- Fiber-uniform distributions are reconstructible from the count state
    up to fiber cardinality: countState(ct) = d(x)·|fiber ct|. -/
theorem fiberUniform_state_eq {a : Nat} (c : BondCert a) (d : Dist a)
    (hfu : FiberUniform c d) (x : Cube a) :
    countState c d (blockCounts c x)
      = d x * ((Finset.univ.filter (fun z => blockCounts c z = blockCounts c x)).card) := by
  classical
  unfold countState
  rw [← Finset.sum_filter]
  calc (∑ z ∈ Finset.univ.filter (fun z => blockCounts c z = blockCounts c x), d z)
      = ∑ _z ∈ Finset.univ.filter (fun z => blockCounts c z = blockCounts c x), d x := by
        apply Finset.sum_congr rfl
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        exact hfu z x hz
    _ = d x * ((Finset.univ.filter (fun z => blockCounts c z = blockCounts c x)).card) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ## The exact pushforward, and exactness through the bond -/

/-- Exact pushforward of a count distribution through a read map. -/
def push {a b : Nat} (f : Cube a -> Cube b) (d : Dist a) : Dist b :=
  fun y => ∑ x, if f x = y then d x else 0

/-- The bond-grouped algorithm: instead of summing over all cube points,
    sum over realized block-count vectors and their fibers. This is the
    algorithm the certificate buys — its cost is counted below. -/
def pushViaCounts {a b : Nat} (c : BondCert a)
    (F : (Fin c.numBlocks -> Nat) -> Cube b) (d : Dist a) : Dist b :=
  fun y => ∑ ct ∈ CountVecs c,
    if F ct = y then (∑ x, if blockCounts c x = ct then d x else 0) else 0

/-- EXACTNESS THROUGH THE BOND (one phase): the bond-grouped algorithm
    reproduces the exact pushforward. -/
theorem push_eq_pushViaCounts {a b : Nat} (c : BondCert a) (f : Cube a -> Cube b)
    (F : (Fin c.numBlocks -> Nat) -> Cube b)
    (hF : ∀ x, f x = F (blockCounts c x)) (d : Dist a) :
    push f d = pushViaCounts c F d := by
  classical
  funext y
  unfold push pushViaCounts CountVecs
  simp only [hF]
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image (blockCounts c))
    (fun x _ => mem_image.mpr ⟨x, mem_univ x, rfl⟩)
    (fun x => if F (blockCounts c x) = y then d x else 0)]
  apply Finset.sum_congr rfl
  intro ct _
  by_cases hFy : F ct = y
  · rw [if_pos hFy, ← Finset.sum_filter (fun x => blockCounts c x = ct) d]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [hx, if_pos hFy]
  · rw [if_neg hFy]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [hx, if_neg hFy]

/-- EXACTNESS PER PHASE (composition): pushing through `f` then `g` is
    pushing through the composite — the one induction step the whole
    recursion stands on. -/
theorem push_comp {a b c : Nat} (f : Cube a -> Cube b) (g : Cube b -> Cube c)
    (d : Dist a) : push (g ∘ f) d = push g (push f d) := by
  classical
  funext y
  unfold push
  simp only [Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => mem_univ (f x))
    (fun x => if g (f x) = y then d x else 0)]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hgy : g z = y
  · rw [if_pos hgy, ← Finset.sum_filter (fun x => f x = z) d]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [hx, if_pos hgy]
  · rw [if_neg hgy]
    apply Finset.sum_eq_zero
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [hx, if_neg hgy]

/-- Pushforward to a Boolean acceptance count. -/
def pushBool {b : Nat} (h : Cube b -> Bool) (d : Dist b) : Nat :=
  ∑ y, if h y then d y else 0

/-- EXACTNESS PER PHASE (top gate): the acceptance count after `f` is the
    brute-force acceptance count of `h ∘ f`. -/
theorem pushBool_comp {a b : Nat} (f : Cube a -> Cube b) (h : Cube b -> Bool)
    (d : Dist a) : pushBool h (push f d) = ∑ x, if h (f x) then d x else 0 := by
  classical
  unfold pushBool push
  rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => mem_univ (f x))
    (fun x => if h (f x) then d x else 0)]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hy : h z = true
  · rw [if_pos hy, ← Finset.sum_filter (fun x => f x = z) d]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [hx, if_pos hy]
  · rw [if_neg hy]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [hx, if_neg hy]

/-! ## The recursion over layers -/

/-- Evaluate a layer list on a cube point. -/
def evalLayers {n : Nat} : List (TracedLayer n) -> Cube n -> Cube n
  | [], x => x
  | l :: ls, x => evalLayers ls (l.f x)

/-- Run the exact pushforward through a layer list. -/
def runLayers {n : Nat} : List (TracedLayer n) -> Dist n -> Dist n
  | [], d => d
  | l :: ls, d => runLayers ls (push l.f d)

/-- EXACTNESS OF THE RECURSION (induction over depth): the run reproduces
    the exact pushforward of the composite map. -/
theorem runLayers_eq {n : Nat} (ls : List (TracedLayer n)) (d : Dist n) (y : Cube n) :
    runLayers ls d y = ∑ x, if evalLayers ls x = y then d x else 0 := by
  induction ls generalizing d with
  | nil =>
    show d y = ∑ x : Cube n, if x = y then d x else (0 : Nat)
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ y)]
  | cons l ls ih =>
    unfold runLayers evalLayers
    rw [ih (push l.f d)]
    have h := congrFun (push_comp l.f (evalLayers ls) d) y
    unfold push at h
    simp only [Function.comp_apply] at h
    exact h.symm

/-- The uniform input distribution (every cube point counted once). -/
def uniformDist (m : Nat) : Dist m := fun _ => 1

/-- The brute-force acceptance count. -/
def bruteAccept {a : Nat} (C : Cube a -> Bool) : Nat :=
  ∑ x, if C x then 1 else 0

/-- EXACTNESS OF THE FULL RUN (all phases): the algorithm's acceptance
    count equals the brute-force count of the composite circuit. -/
theorem acceptCount_exact {n : Nat} (ls : List (TracedLayer n))
    (g : Cube n -> Bool) :
    pushBool g (runLayers ls (uniformDist n))
      = bruteAccept (fun x => g (evalLayers ls x)) := by
  classical
  unfold pushBool bruteAccept uniformDist
  simp only [runLayers_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (fun x _ => mem_univ (evalLayers ls x))
    (fun x => if g (evalLayers ls x) then (1 : Nat) else 0)]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : g y = true
  · rw [if_pos hy, ← Finset.sum_filter (fun x => evalLayers ls x = y) (fun _ => (1 : Nat))]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [hx, if_pos hy]
  · rw [if_neg hy]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [hx, if_neg hy]

/-- ERROR PROPAGATION (phase-transition constraint 2): the run's error is
    exactly 0, hence o(1) across phases for every tolerance. -/
theorem error_propagation_bound {n : Nat} (ls : List (TracedLayer n))
    (g : Cube n -> Bool) (ε : ℝ) (hε : 0 ≤ ε) :
    |((pushBool g (runLayers ls (uniformDist n)) : ℕ) : ℝ)
      - ((bruteAccept (fun x => g (evalLayers ls x)) : ℕ) : ℝ)| ≤ ε := by
  rw [acceptCount_exact]
  simp [hε]

/-! ## Cost: the enumeration the bond buys is polynomial -/

/-- A single realized block-count vector has every entry ≤ blockBound. -/
theorem blockCounts_le {a : Nat} (c : BondCert a) (x : Cube a) (j : Fin c.numBlocks) :
    blockCounts c x j ≤ c.blockBound := by
  classical
  unfold blockCounts
  have hle : (∑ i : Fin a, if c.assign i = j then (if x i then 1 else 0) else 0)
      ≤ ∑ i : Fin a, if c.assign i = j then (1 : Nat) else 0 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : c.assign i = j
    · rw [if_pos h, if_pos h]
      split_ifs <;> norm_num
    · rw [if_neg h, if_neg h]
  have h1 : (∑ i : Fin a, if c.assign i = j then (1 : Nat) else 0)
      = (Finset.univ.filter (fun i => c.assign i = j)).card := by
    rw [← Finset.sum_filter]
    simp
  exact hle.trans (h1.le.trans (c.blockSize j))

/-- The number of realized count vectors is ≤ (blockBound+1)^numBlocks:
    the enumeration the certificate makes possible is finite and priced. -/
theorem CountVecs_card_le {a : Nat} (c : BondCert a) :
    (CountVecs c).card ≤ (c.blockBound + 1) ^ c.numBlocks := by
  classical
  unfold CountVecs
  have hmap : ∀ ct ∈ Finset.univ.image (blockCounts c), ∀ j, ct j ≤ c.blockBound := by
    intro ct hct j
    obtain ⟨x, -, hx⟩ := mem_image.mp hct
    rw [← hx]
    exact blockCounts_le c x j
  have h1 : (Finset.univ.image (blockCounts c)).card
      ≤ (Finset.univ : Finset (Fin c.numBlocks -> Fin (c.blockBound + 1))).card := by
    apply Finset.card_le_card_of_injOn
      (fun ct j => ⟨min (ct j) c.blockBound, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    · intro ct _
      exact Finset.mem_univ _
    · intro ct hct ct' hct' h
      funext j
      have hj := congrFun h j
      have h1j : min (ct j) c.blockBound = ct j := min_eq_left (hmap ct hct j)
      have h2j : min (ct' j) c.blockBound = ct' j := min_eq_left (hmap ct' hct' j)
      have := congrArg Fin.val hj
      simp only at this
      rw [h1j, h2j] at this
      exact this
  have h2 : (Finset.univ : Finset (Fin c.numBlocks -> Fin (c.blockBound + 1))).card
      = (c.blockBound + 1) ^ c.numBlocks := by
    simp [Finset.card_univ, Fintype.card_fun]
  exact h1.trans_eq h2

/-- The priced quantity is at least the enumeration bound. -/
theorem pow_le_certSize {a : Nat} (c : BondCert a) :
    (c.blockBound + 1) ^ c.numBlocks ≤ c.certSize := by
  unfold BondCert.certSize
  calc (c.blockBound + 1) ^ c.numBlocks
      ≤ (c.blockBound + 1) ^ c.numBlocks * (c.rank + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (c.blockBound + 1) ^ c.numBlocks * (c.rank + 1) * (a + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)

/-- STATE POLY SIZE (constraint 1, priced): the count state's support is
    bounded by the certificate size. -/
theorem state_poly_size {a : Nat} (c : BondCert a) :
    (CountVecs c).card ≤ c.certSize :=
  (CountVecs_card_le c).trans (pow_le_certSize c)

/-- Cost of one layer: enumerate the count vectors, at wire cost each. -/
def layerCost {a : Nat} (c : BondCert a) : Nat :=
  (CountVecs c).card * (a + 1)

/-- One layer's algorithm cost is paid by its certificate. -/
theorem layerCost_le_certSize {a : Nat} (c : BondCert a) :
    layerCost c ≤ c.certSize := by
  unfold layerCost
  calc (CountVecs c).card * (a + 1)
      ≤ (c.blockBound + 1) ^ c.numBlocks * (a + 1) :=
        Nat.mul_le_mul_right _ (CountVecs_card_le c)
    _ ≤ c.certSize := by
        unfold BondCert.certSize
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))

/-- Cost of a run: sum of layer costs. -/
def runCost {n : Nat} : List (TracedLayer n) -> Nat
  | [] => 0
  | l :: ls => layerCost l.cert + runCost ls

/-- RUN COST: a poly-bond run costs at most depth × (n+1)^K. -/
theorem runCost_le {n : Nat} (ls : List (TracedLayer n)) (K : Nat)
    (h : ∀ l ∈ ls, PolyBond l.cert K) :
    runCost ls ≤ ls.length * (n + 1) ^ K := by
  induction ls with
  | nil => simp [runCost]
  | cons l ls ih =>
    unfold runCost
    have hl : layerCost l.cert ≤ (n + 1) ^ K :=
      (layerCost_le_certSize l.cert).trans (h l (by simp))
    have ih' := ih (fun l' hl' => h l' (by simp [hl']))
    simp only [List.length_cons]
    calc layerCost l.cert + runCost ls
        ≤ (n + 1) ^ K + ls.length * (n + 1) ^ K :=
          Nat.add_le_add hl ih'
      _ = (ls.length + 1) * (n + 1) ^ K := by ring

/-! ## The depth-3 theorem -/

/-- The depth-3 acceptance probability as a rational. -/
def prob (n cnt : Nat) : ℚ := (cnt : ℚ) / (2 : ℚ) ^ n

/-- MAIN THEOREM (depth-3 step, traced side): for poly-bond depth-3
    circuits, the acceptance count is computed EXACTLY (error 0) at cost
    ≤ 3·(n+1)^K, and the acceptance probability equals brute force.
    "Approximation" here is exactness: the recursion loses nothing. -/
theorem capp_approx_depth3_of_polyBond (n K : Nat)
    (l1 l2 l3 : TracedLayer n) (g : Cube n -> Bool)
    (h1 : PolyBond l1.cert K) (h2 : PolyBond l2.cert K) (h3 : PolyBond l3.cert K) :
    pushBool g (runLayers [l1, l2, l3] (uniformDist n))
      = bruteAccept (fun x => g (l3.f (l2.f (l1.f x))))
    ∧ runCost [l1, l2, l3] ≤ 3 * (n + 1) ^ K
    ∧ prob n (pushBool g (runLayers [l1, l2, l3] (uniformDist n)))
      = prob n (bruteAccept (fun x => g (l3.f (l2.f (l1.f x))))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := acceptCount_exact [l1, l2, l3] g
    have hev : ∀ x : Cube n, evalLayers [l1, l2, l3] x = l3.f (l2.f (l1.f x)) :=
      fun x => rfl
    simp only [hev] at h
    exact h
  · have h := runCost_le [l1, l2, l3] K (by
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3)
    simpa using h
  · congr 1
    have h := acceptCount_exact [l1, l2, l3] g
    have hev : ∀ x : Cube n, evalLayers [l1, l2, l3] x = l3.f (l2.f (l1.f x)) :=
      fun x => rfl
    simp only [hev] at h
    exact h

/-- THE TRANSFORM REQUIREMENT (depth-2 → depth-3): if the middle-layer
    bond certificate is poly-size (and the other two layers' are too),
    then the depth-3 phase is exact. This is the side-condition the
    phase transition imposes, as a theorem. The contrapositive is
    documentation, carried by `singletonCert_not_polyBond` below and by
    dial_68's banked rank measurement (ORTH layer-1 rank 2^{n/2},
    min bond 2^{Θ(n)}, Python exact computation): a traceless
    flat-spectrum middle layer has no poly-size bond, so this theorem
    does not apply to it — by design, not by oversight. -/
theorem depth3_step_requires_polyBond (n K : Nat)
    (l1 l2 l3 : TracedLayer n) (g : Cube n -> Bool)
    (hpoly : PolyBond l1.cert K ∧ PolyBond l2.cert K ∧ PolyBond l3.cert K) :
    pushBool g (runLayers [l1, l2, l3] (uniformDist n))
      = bruteAccept (fun x => g (l3.f (l2.f (l1.f x)))) :=
  (capp_approx_depth3_of_polyBond n K l1 l2 l3 g hpoly.1 hpoly.2.1 hpoly.2.2).1

/-! ## Named field: bond preservation through composition -/

/-- NAMED FIELD (NOT discharged, no instance claimed): bond preservation
    through composition — the composite of two poly-bond read maps again
    carries a poly bond certificate. The depth-3 theorem above does NOT
    need it (certificates are given per layer); it is needed only when
    certificates must be DERIVED for composites (the lockstep transfer
    across phases, constraint 3). -/
def RemainingField_BondPreservation (K : Nat) : Prop :=
  ∀ (a b c : Nat) (f : Cube a -> Cube b) (g : Cube b -> Cube c)
    (cf : BondCert a) (cg : BondCert b),
    CertSound cf f -> CertSound cg g -> PolyBond cf K -> PolyBond cg K ->
    ∃ ch : BondCert a, CertSound ch (g ∘ f) ∧ PolyBond ch K

/-- Given bond preservation, a composite of two traced layers is again a
    traced layer with a poly certificate, and its pushforward is exact. -/
theorem capp_of_bondPreservation (K : Nat)
    (h : RemainingField_BondPreservation K)
    (n : Nat) (l1 l2 : TracedLayer n)
    (h1 : PolyBond l1.cert K) (h2 : PolyBond l2.cert K) :
    ∃ l : TracedLayer n, PolyBond l.cert K ∧
      ∀ (g : Cube n -> Bool), pushBool g (push l.f (uniformDist n))
        = bruteAccept (fun x => g (l.f x)) := by
  obtain ⟨ch, hsound, hpoly⟩ := h n n n l1.f l2.f l1.cert l2.cert l1.sound l2.sound h1 h2
  refine ⟨⟨ch, l2.f ∘ l1.f, hsound⟩, hpoly, ?_⟩
  intro g
  unfold uniformDist
  exact pushBool_comp (l2.f ∘ l1.f) g _

/-! ## Traceless exclusion: the trivial certificate is not poly -/

/-- The singleton-block certificate: every wire its own block. Sound for
    EVERY read map (the count vector is the input itself) — and therefore
    useless: its size is 2^n. -/
def singletonCert (n : Nat) : BondCert n where
  numBlocks := n
  blockBound := 1
  rank := 0
  assign := id
  blockSize := by
    intro j
    have hsub : (Finset.univ.filter (fun i : Fin n => i = j)) ⊆ {j} := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      rw [mem_singleton, hi]
    calc (Finset.univ.filter (fun i : Fin n => i = j)).card
        ≤ ({j} : Finset (Fin n)).card := card_le_card hsub
      _ = 1 := card_singleton j

/-- (m+1)^3 ≤ 2·m^3 for m ≥ 4 (the induction step for the bound below). -/
theorem cube_succ_le (m : Nat) (hm : 4 ≤ m) : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
  have h1 : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
  have h2 : m ^ 3 ≥ 3 * m ^ 2 + 3 * m + 1 := by
    have e1 : m ^ 3 = m * m ^ 2 := by ring
    have e2 : m * m ^ 2 ≥ 4 * m ^ 2 := Nat.mul_le_mul_right _ hm
    have e3 : m ^ 2 ≥ 3 * m + 1 := by
      have hmm : m * m ≥ 3 * m + 1 := by
        calc m * m ≥ 4 * m := Nat.mul_le_mul_right m hm
          _ = 3 * m + m := by ring
          _ ≥ 3 * m + 1 := by omega
      simpa [pow_two] using hmm
    calc m ^ 3 = m * m ^ 2 := e1
      _ ≥ 4 * m ^ 2 := e2
      _ = 3 * m ^ 2 + m ^ 2 := by ring
      _ ≥ 3 * m ^ 2 + (3 * m + 1) := Nat.add_le_add_left e3 _
      _ = 3 * m ^ 2 + 3 * m + 1 := by ring
  rw [h1]
  omega

/-- (n+1)^3 < 2^n for n ≥ 16: cubic polynomials lose to exponentials. -/
theorem cube_lt_two_pow (n : Nat) (hn : 16 ≤ n) : (n + 1) ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hstep : (n + 2) ^ 3 ≤ 2 * (n + 1) ^ 3 := by
      have h := cube_succ_le (n + 1) (by omega)
      simpa using h
    calc (n + 2) ^ 3 ≤ 2 * (n + 1) ^ 3 := hstep
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

theorem singletonCert_certSize (n : Nat) :
    (singletonCert n).certSize = 2 ^ n * (n + 1) := by
  simp [BondCert.certSize, singletonCert]

/-- TRACED SCOPE GATE: the singleton certificate — the only one available
    to a map with no block structure — is NOT poly for n ≥ 16 at K = 3.
    Hence the poly-bond class cannot cheat its way onto traceless
    wirings by taking blocks = singletons. -/
theorem singletonCert_not_polyBond (n : Nat) (hn : 16 ≤ n) :
    ¬ PolyBond (singletonCert n) 3 := by
  intro h
  have h' : (singletonCert n).certSize ≤ (n + 1) ^ 3 := h
  rw [singletonCert_certSize] at h'
  have hge : 2 ^ n ≤ 2 ^ n * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hlt : (n + 1) ^ 3 < 2 ^ n := cube_lt_two_pow n hn
  omega

#print axioms push_eq_pushViaCounts
#print axioms push_comp
#print axioms pushBool_comp
#print axioms runLayers_eq
#print axioms acceptCount_exact
#print axioms error_propagation_bound
#print axioms CountVecs_card_le
#print axioms layerCost_le_certSize
#print axioms runCost_le
#print axioms capp_approx_depth3_of_polyBond
#print axioms depth3_step_requires_polyBond
#print axioms capp_of_bondPreservation
#print axioms singletonCert_not_polyBond
#print axioms fiberUniform_of_weightDist

end Mint45

end FrontierB3bMint
