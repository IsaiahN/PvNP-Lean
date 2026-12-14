import Mathlib.Tactic
import PaperLib.Computability.Complexity.Negligible
import PaperLib.Computability.Complexity.ComputationalIndistinguishability
import PaperLib.Computability.Complexity.HardcoreLemma
import PaperLib.Computability.Complexity.StatisticalDifference
import PaperLib.Computability.Complexity.OneWayFunctions.Basic

/-!
# ToyHillSpec - THE HILL CONSTRUCTION RUNNING AT TOY SCALE: A FINITE INSTANCE
OF OWF -> HARDCORE BIT -> NEXT-BLOCK PSEUDOENTROPY -> HASHED EXTRACTION,
WITH EVERY COUNT EXACT AND THE ASYMPTOTIC ITERATION PRICED

THE ONE QUESTION: CAN THE HILL ASSEMBLY'S NEXT GRADE BE CERTIFIED - not the
crossing merely NAMED (HillAssemblySpec), but the pseudoentropy iteration
EXERCISED on a finite object where every count is exact: a finite one-way map,
a hardcore predicate whose success counts are computed exactly, a finite
universal hash family with exact collision counts, a next-block generator whose
real and pseudo distributions are counted pointwise, and the `k`-fold iteration
proved for every `k`?

WHAT THIS FILE IS: a fully finite, self-contained toy instance. Every carrier
is a `Fin` type, every distribution is an integer count function, every
adversary family is a finite list of closed forms, and every claim below is a
closed decidable proposition (`decide`) or a finite-sum identity proved by
induction. Nothing is asymptotic here except the one atom explicitly PRICED.

THE TOY WORLD.
- The seed world `W = Fin 8` and the OWF output world `V = Fin 4`.
- The compressing map `lossy x = x % 4` (two-to-one) and the permutation
  `perm` (an explicit table, inverse `permInv`).
- The hardcore bit `b x = (4 <= x)`, the high bit of the seed.
- The hash family `dotBit s x`, the `F_2`-dot-product of the three bits of
  `s` and `x`, keyed by `s : W`.

WHAT IS PROVED (exactly what the counts support).
- ONE-WAY FACE: `lossy` has fibres of cardinality exactly `2`, and NO function
  `V -> W` inverts it (pigeonhole, `8 > 4`) - one-wayness against the whole
  function space. The permutation escapes every form of the finite inverter
  family `candInv` (`oneWay_toy`).
- HARDCORE FACE: for EVERY predictor `p : V -> Bool`, the number of seeds on
  which `p (lossy x)` predicts `b x` is EXACTLY `4` of `8` - not merely at most,
  exactly; the advantage is exactly zero (`hardcore_exact`). Against the
  permutation the finite predictor family `candPred` is likewise held to `<= 4`
  (`hardcore_toy`), and the inverse-table predictor is exhibited as the
  boundary the family lacks (`invTable_outside`): it predicts perfectly.
- HASH FACE: `dotBit` is a universal hash family with EXACT collision count
  `4` of `8` for every distinct pair (`dotBit_collision`), and for every
  nonzero `x`, exactly `4` of `8` seeds hash it to `true` and `4` to `false`
  (`dotBit_balance_true`, `dotBit_balance_false`) - exact extraction.
- NEXT-BLOCK / PSEUDOENTROPY FACE: the one-block generator
  `realNext x = (perm x, b x)` is injective; its count function has total `8`
  and each point at most `1`, while the pseudo distribution (independent
  uniform bit on the same first block) has total `16`. For EVERY test in the
  finite family `candDist` the two expectations are EXACTLY equal
  (`candDist_indist`), while `dStar` (the inverse-table test) separates them
  with exact advantage `1/2` (`dStar_separates`) - so the family is the real
  boundary, not a tautology.
- ITERATION FACE: for every `k` and every product test drawn from the family,
  the `k`-fold product satisfies the exact scaling identity
  `2 ^ k * (real expectation) = (uniform expectation)` (`iterated_indist`).
  The real mass `8 ^ k` and the pseudo mass `16 ^ k` differ by exactly `k`
  bits (`mass_gap`) - the pseudoentropy stretches by exactly one bit per
  block, with every count exact.
- THE FINITE NO-GO: against ALL tests a stretching deterministic generator
  CANNOT be pseudorandom (`no_finite_prg`, the support test). This is the
  banked negative that says precisely why the toy certifies pseudoentropy and
  not pseudorandomness.

WHAT IS NOT PROVED (named, priced, never faked): `HillIteration`, the
asymptotic pseudoentropy-to-pseudorandomness step (HILL's iteration lemma),
stated over the upstream `IsAverageCaseOneWay` / `ComputationallyIndistinguishable`
predicates. At finite scale it is refuted (`no_finite_prg`); at the
asymptotic grade, with poly-size tests, it is exactly the open atom. Its
pre-registered refuter is `HillIterationRefuter` (a one-way function with no
PRG), which is proved to refute the atom. No theorem here claims that a
one-way function, a PRG or a PRF exists; no P = NP and no P != NP claim.

THE UPSTREAM CONSUMPTION (at the upstream's grade, never merged): the GLM
dense-measure core (`IsDenseMeasure.sum_ge` of `isDenseMeasure_uniform`) and
the statistical-distance bridge (`statisticalDistance_eq_dist`) are consumed
as data; both are local to the toy carrier `Fin 2`.

THE HONEST SCOPE: every hypothesis, instance, family and price is a FILTER on
the receipts, never a claim about SAT, circuits, or the world. The two-grade
discipline holds: the formal grade stays open; the manufactured grade is the
acceptance layer's object. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

open Cslib.Probability.PMF

namespace ToyHill

/-! ### 0. THE COUNTING VOCABULARY (finite distributions as integer counts) -/

/-- The fibre count of `F` at `z`: the number of preimages. A finite
distribution is a count function of this shape. -/
def pushCount {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (F : α → β) (z : β) : ℕ :=
  (Finset.univ.filter fun x => F x = z).card

/-- The fibre counts of any map sum to the size of the domain - the count
distributions here are honest (their total mass is the number of seeds). -/
theorem sum_pushCount {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (F : α → β) : ∑ z, pushCount F z = Fintype.card α := by
  have H : Set.MapsTo F (↑(Finset.univ : Finset α)) (↑(Finset.univ : Finset β)) := by
    intro a _; exact Finset.mem_univ _
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α)) (f := F) H
  simpa [pushCount] using h.symm

/-- If `F` is injective then every fibre count is at most one - the count
distribution is supported on the image, each point once. -/
theorem pushCount_le_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {F : α → β} (hF : Function.Injective F) (z : β) : pushCount F z ≤ 1 := by
  unfold pushCount
  rw [Finset.card_le_one]
  intro a ha c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
  exact hF (by rw [ha, hc])

/-- The `L1` numerator of two count distributions (twice the statistical
distance when both have the same total mass). -/
@[reducible] def l1Num {β : Type*} [Fintype β] (a b : β → ℕ) : ℕ :=
  ∑ z, (max (a z) (b z) - min (a z) (b z))

/-! ### 1. THE TOY ONE-WAY WORLD (the seed world `W`, the output world `V`) -/

/-- The toy seed world: 3-bit strings. -/
abbrev W := Fin 8

/-- The toy OWF output world: 2-bit strings. -/
abbrev V := Fin 4

/-- The toy hardcore bit: the high bit of the seed. -/
def b (x : W) : Bool := decide (4 ≤ x.val)

/-- The toy compressing one-way candidate: `x ↦ x % 4` (two-to-one). -/
def lossy (x : W) : V := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The toy permutation, an explicit table. -/
def perm : W → W := ![3, 1, 4, 6, 2, 7, 0, 5]

/-- The inverse table of `perm`. -/
def permInv : W → W := ![6, 1, 4, 0, 2, 7, 3, 5]

theorem perm_left_inv : ∀ x : W, permInv (perm x) = x := by decide

theorem perm_right_inv : ∀ x : W, perm (permInv x) = x := by decide

theorem perm_injective : Function.Injective perm := by
  intro a c h
  have := congrArg permInv h
  simpa [perm_left_inv] using this

/-- Every fibre of the compressing map has exactly two seeds. -/
theorem lossy_fibre : ∀ y : V, pushCount lossy y = 2 := by decide

/-- On each fibre of `lossy`, the hardcore bit is exactly balanced: one seed
with `b = true`, one with `b = false`. -/
theorem lossy_b_fibre : ∀ (y : V) (c : Bool),
    (Finset.univ.filter fun x : W => lossy x = y ∧ b x = c).card = 1 := by decide

/-- **THE ONE-WAY FACE (against the WHOLE function space):** no function
`V → W` inverts `lossy` - a hypothetical inverse would make the two-to-one map
injective, contradicting `8 > 4`. -/
theorem no_inverse_lossy : ¬ ∃ g : V → W, ∀ x : W, g (lossy x) = x := by
  rintro ⟨g, hg⟩
  have hinj : Function.Injective lossy := by
    intro a c h
    rw [← hg a, ← hg c, h]
  have hc : Fintype.card W ≤ Fintype.card V := Fintype.card_le_of_injective lossy hinj
  exact absurd hc (by decide)

/-- The finite inverter family for the permutation: eight closed forms. -/
def candInv : Fin 8 → W → W
  | 0 => id
  | 1 => fun x => x + 1
  | 2 => fun x => x + 5
  | 3 => fun x => x * 3
  | 4 => fun x => x * 7
  | 5 => fun x => x * x
  | 6 => fun x => x * x + 1
  | 7 => fun x => x + x

/-- **THE TOY OWF INSTANCE (PROVED):** the permutation escapes every form of
the finite inverter family. -/
theorem oneWay_toy : ∀ i : Fin 8, ∃ x : W, candInv i (perm x) ≠ x := by decide

/-! ### 2. THE HARDCORE FACE (exact success counts, not merely bounds) -/

/-- **THE HARDCORE EXACT COUNT (PROVED):** for EVERY predictor `p : V → Bool`,
exactly `4` of the `8` seeds are predicted correctly. The advantage is
therefore exactly zero - no predictor does better, and none does worse. -/
theorem hardcore_exact (p : V → Bool) :
    (Finset.univ.filter fun x : W => p (lossy x) = b x).card = 4 := by
  revert p
  decide

/-- The bound form: no predictor exceeds one half. -/
theorem hardcore_bound (p : V → Bool) :
    (Finset.univ.filter fun x : W => p (lossy x) = b x).card ≤ 4 := by
  rw [hardcore_exact]

/-- The advantage numerator is exactly zero: twice the success count is the
size of the seed space. -/
theorem hardcore_advantage_zero (p : V → Bool) :
    2 * (Finset.univ.filter fun x : W => p (lossy x) = b x).card = 8 := by
  rw [hardcore_exact]

/-- The finite predictor family against the permutation. -/
def candPred : Fin 8 → W → Bool
  | 0 => fun _ => false
  | 1 => fun _ => true
  | 2 => fun y => decide (4 ≤ y.val)
  | 3 => fun y => decide (y.val % 2 = 0)
  | 4 => fun y => decide (y.val < 4)
  | 5 => fun y => decide (y.val % 2 = 1)
  | 6 => fun y => decide (y.val % 3 = 0)
  | 7 => fun y => decide (2 ≤ y.val ∧ y.val ≤ 5)

/-- **THE PERMUTATION HARDCORE INSTANCE (PROVED):** every predictor in the
family is held to one half. -/
theorem hardcore_toy : ∀ i : Fin 8,
    (Finset.univ.filter fun x : W => candPred i (perm x) = b x).card ≤ 4 := by decide

/-- The inverse-table predictor - the boundary the family lacks. It predicts
`b x` from `perm x` perfectly, because it inverts the permutation. -/
theorem invTable_predicts : ∀ x : W, b (permInv (perm x)) = b x := by
  intro x; rw [perm_left_inv]

/-- The inverse-table predictor scores perfectly: `8` of `8`. -/
theorem invTable_perfect :
    (Finset.univ.filter fun x : W => b (permInv (perm x)) = b x).card = 8 := by decide

/-- **THE BOUNDARY IS REAL:** the inverse-table predictor is not one of the
family's forms - so the toy hardness is a statement about the family, exactly
as the corridor's toy discipline requires. -/
theorem invTable_outside : ∀ i : Fin 8, ∃ y : W, candPred i y ≠ b (permInv y) := by decide

/-! ### 3. THE HASH FACE (a finite universal family with exact counts) -/

/-- The `F_2`-dot-product hash: parity of the bitwise overlap of `s` and `x`. -/
def dotBit (s x : W) : Bool :=
  decide ((∑ i : Fin 3,
    if x.val.testBit i.val && s.val.testBit i.val then 1 else 0) % 2 = 1)

/-- The zero input hashes to `false` under every key. -/
theorem dotBit_zero : ∀ s : W, dotBit s 0 = false := by decide

/-- **EXACT UNIVERSALITY (PROVED):** for every distinct pair, exactly `4` of
the `8` keys collide - collision probability exactly `1/2 = 1/|Bool|`. -/
theorem dotBit_collision (x y : W) (hxy : x ≠ y) :
    (Finset.univ.filter fun s : W => dotBit s x = dotBit s y).card = 4 := by
  revert x y
  decide

/-- **EXACT EXTRACTION, true side (PROVED):** every nonzero `x` is hashed to
`true` by exactly `4` of the `8` keys. -/
theorem dotBit_balance_true (x : W) (hx : x ≠ 0) :
    (Finset.univ.filter fun s : W => dotBit s x = true).card = 4 := by
  revert x
  decide

/-- **EXACT EXTRACTION, false side (PROVED):** likewise exactly `4` to `false`. -/
theorem dotBit_balance_false (x : W) (hx : x ≠ 0) :
    (Finset.univ.filter fun s : W => dotBit s x = false).card = 4 := by
  revert x
  decide

/-- A finite universal hash family: every distinct pair collides on at most a
`1/|V|` fraction of the seed space (the Carter-Wegman collision condition). -/
def IsUniversalHash {S U V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    (H : S → U → V) : Prop :=
  ∀ x y : U, x ≠ y →
    (Finset.univ.filter fun s : S => H s x = H s y).card * Fintype.card V ≤
      Fintype.card S

/-- **THE HASH FAMILY IS UNIVERSAL (PROVED):** the exact collision count
`4` gives `4 * 2 <= 8`. -/
theorem dotBit_universal : IsUniversalHash dotBit := by
  intro x y hxy
  rw [dotBit_collision x y hxy]
  simp [Fintype.card_bool]

/-! ### 4. THE NEXT-BLOCK PSEUDOENTROPY GENERATOR (exact counts) -/

/-- The one-block generator: the OWF output together with the hardcore bit. -/
def realNext (x : W) : W × Bool := (perm x, b x)

theorem realNext_injective : Function.Injective realNext := by
  intro x y h
  exact perm_injective (congrArg Prod.fst h)

/-- The real one-block count distribution. -/
def realCount (z : W × Bool) : ℕ := pushCount realNext z

/-- Each point is hit at most once (injectivity). -/
theorem realCount_le_one (z : W × Bool) : realCount z ≤ 1 :=
  pushCount_le_one realNext_injective z

/-- The real mass is the seed count, `8`. -/
theorem sum_realCount : ∑ z : W × Bool, realCount z = 8 := by
  simp only [realCount]
  rw [sum_pushCount]
  decide

/-- The pseudo distribution (uniform bit on the same first block) has mass
`16`. -/
theorem sum_pseudo_one_block : ∑ _z : W × Bool, (1 : ℕ) = 16 := by decide

/-- The `k`-fold product of the one-block generator. -/
def productMap (k : ℕ) (x : Fin k → W) : Fin k → W × Bool := fun i => realNext (x i)

theorem productMap_injective (k : ℕ) : Function.Injective (productMap k) := by
  intro x y h
  funext i
  exact realNext_injective (congrFun h i)

/-- The `k`-fold real count distribution. -/
def realCountK (k : ℕ) (z : Fin k → W × Bool) : ℕ := pushCount (productMap k) z

theorem realCountK_le_one (k : ℕ) (z : Fin k → W × Bool) : realCountK k z ≤ 1 :=
  pushCount_le_one (productMap_injective k) z

/-- The `k`-fold real mass is `8 ^ k`. -/
theorem sum_realCountK (k : ℕ) : ∑ z : Fin k → W × Bool, realCountK k z = 8 ^ k := by
  simp only [realCountK]
  rw [sum_pushCount, Fintype.card_fun]
  simp

/-- The `k`-fold pseudo mass is `16 ^ k`. -/
theorem sum_pseudoCountK (k : ℕ) :
    ∑ _z : Fin k → W × Bool, (1 : ℕ) = 16 ^ k := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun]
  simp [Fintype.card_prod, Fintype.card_bool]

/-- **THE EXACT PSEUDOENTROPY GAP (PROVED):** for `k > 0` the pseudo mass
strictly exceeds the real mass - one bit per block, exactly. -/
theorem mass_gap (k : ℕ) (hk : 0 < k) : 8 ^ k < 16 ^ k :=
  Nat.pow_lt_pow_left (by decide) (by omega)

/-! ### 5. THE DISTINGUISHER FAMILY AND THE ITERATED EXACT IDENTITY -/

/-- The finite distinguisher family: closed forms on the block, four of which
ignore the hardcore bit and two of which read it in a balanced way. -/
def candDist : Fin 8 → W × Bool → Bool
  | 0 => fun _ => false
  | 1 => fun _ => true
  | 2 => fun z => z.2
  | 3 => fun z => !z.2
  | 4 => fun z => decide (4 ≤ z.1.val)
  | 5 => fun z => decide (z.1.val % 2 = 0)
  | 6 => fun z => decide (z.1.val < 4)
  | 7 => fun z => decide (2 ≤ z.1.val ∧ z.1.val ≤ 5)

/-- **THE ONE-BLOCK EXACT INDISTINGUISHABILITY (PROVED):** for every test in
the family, twice the real expectation equals the uniform expectation - the
two distributions are exactly indistinguishable against the family. -/
theorem candDist_indist : ∀ i : Fin 8,
    2 * (∑ x : W, if candDist i (realNext x) then 1 else 0) =
      ∑ z : W × Bool, if candDist i z then 1 else 0 := by decide

/-- The separating test: does the bit equal `b` of the inverse of the first
block? This is the inverse-table test, outside the family. -/
def dStar (z : W × Bool) : Bool := decide (z.2 = b (permInv z.1))

/-- The separating test always fires on the real distribution. -/
theorem dStar_real : ∑ x : W, (if dStar (realNext x) then 1 else 0) = 8 := by decide

/-- On the pseudo distribution it fires on exactly half the points. -/
theorem dStar_uniform : ∑ z : W × Bool, (if dStar z then 1 else 0) = 8 := by decide

/-- **THE SEPARATION (PROVED):** the inverse-table test distinguishes, with
exact advantage `1/2` - the family is a real boundary. -/
theorem dStar_separates :
    2 * (∑ x : W, (if dStar (realNext x) then 1 else 0)) ≠
      ∑ z : W × Bool, (if dStar z then 1 else 0) := by
  rw [dStar_real, dStar_uniform]
  decide

/-- **THE SEPARATOR IS OUTSIDE THE FAMILY (PROVED):** no family member agrees
with `dStar` everywhere. -/
theorem dStar_outside : ∀ i : Fin 8, ∃ z : W × Bool, candDist i z ≠ dStar z := by decide

/-- **THE ITERATION LEMMA (PROVED):** if every block test satisfies the
balanced identity `2 * real = uniform`, then the `k`-fold product does too,
exactly. This is the pseudoentropy iteration's counting core, with every count
exact. -/
theorem product_indist (k : ℕ) (d : Fin k → W × Bool → Bool)
    (h : ∀ i, 2 * (∑ x : W, if d i (realNext x) then 1 else 0) =
      ∑ z : W × Bool, if d i z then 1 else 0) :
    2 ^ k * (∑ x : Fin k → W, if (∀ i, d i (realNext (x i))) then 1 else 0) =
      ∑ z : Fin k → W × Bool, if (∀ i, d i (z i)) then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => W)).sum_comp]
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => W × Bool)).sum_comp]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsplit : ∀ (x0 : W) (xs : Fin k → W),
        (if (∀ i : Fin (k + 1),
          d i (realNext ((Fin.consEquiv (fun _ : Fin (k + 1) => W)) (x0, xs) i)))
          then (1:ℕ) else 0) =
        (if d 0 (realNext x0) then 1 else 0) *
          (if (∀ i : Fin k, d (Fin.succ i) (realNext (xs i))) then 1 else 0) := by
      intro x0 xs
      simp only [Fin.forall_fin_succ]
      by_cases hp : d 0 (realNext x0)
      · by_cases hq : ∀ i : Fin k, d (Fin.succ i) (realNext (xs i))
        · simp [hp, hq, Fin.consEquiv, Fin.cons_zero, Fin.cons_succ]
        · simp [hp, hq, Fin.consEquiv, Fin.cons_zero, Fin.cons_succ]
      · simp [hp, Fin.consEquiv, Fin.cons_zero]
    have hsplitU : ∀ (z0 : W × Bool) (zs : Fin k → W × Bool),
        (if (∀ i : Fin (k + 1),
          d i ((Fin.consEquiv (fun _ : Fin (k + 1) => W × Bool)) (z0, zs) i))
          then (1:ℕ) else 0) =
        (if d 0 z0 then 1 else 0) *
          (if (∀ i : Fin k, d (Fin.succ i) (zs i)) then 1 else 0) := by
      intro z0 zs
      simp only [Fin.forall_fin_succ]
      by_cases hp : d 0 z0
      · by_cases hq : ∀ i : Fin k, d (Fin.succ i) (zs i)
        · simp [hp, hq, Fin.consEquiv, Fin.cons_zero, Fin.cons_succ]
        · simp [hp, hq, Fin.consEquiv, Fin.cons_zero, Fin.cons_succ]
      · simp [hp, Fin.consEquiv, Fin.cons_zero]
    simp only [hsplit, hsplitU]
    rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
    rw [pow_succ]
    calc 2 ^ k * 2 * ((∑ i, if d 0 (realNext i) then 1 else 0) *
          (∑ xs : Fin k → W, if (∀ i : Fin k, d i.succ (realNext (xs i))) then 1 else 0))
        = (2 * (∑ i, if d 0 (realNext i) then 1 else 0)) *
            (2 ^ k * (∑ xs : Fin k → W,
              if (∀ i : Fin k, d i.succ (realNext (xs i))) then 1 else 0)) := by ring
      _ = (∑ z : W × Bool, if d 0 z then 1 else 0) *
            (∑ zs : Fin k → W × Bool,
              if (∀ i : Fin k, d i.succ (zs i)) then 1 else 0) := by
          rw [h 0, ih (fun i => d (Fin.succ i)) (fun i => h (Fin.succ i))]

/-- **THE TOY INSTANCE OF THE ITERATION (PROVED):** for every `k` and every
choice of family tests per block, the exact scaling identity holds. -/
theorem iterated_indist (k : ℕ) (c : Fin k → Fin 8) :
    2 ^ k * (∑ x : Fin k → W,
        if (∀ i, candDist (c i) (realNext (x i))) then 1 else 0) =
      ∑ z : Fin k → W × Bool, if (∀ i, candDist (c i) (z i)) then 1 else 0 :=
  product_indist k (fun i => candDist (c i)) (fun i => candDist_indist (c i))

/-- **THE EXACT STATISTICAL DISTANCE OF THE ONE BLOCK (PROVED):** against
uniform on the `16` points, the `L1` numerator is `16`, i.e. statistical
distance exactly `16 / (2 * 16) = 1/2`. -/
theorem statDist_real_uniform_num :
    l1Num (fun z : W × Bool => 2 * realCount z) (fun _ => 1) = 16 := by decide

/-! ### 6. THE FINITE NO-GO AND THE PRICED ATOM

The finite caricature: a deterministic generator that stretches and is exactly
uniform against EVERY test. It is IMPOSSIBLE - the support test kills it. The
asymptotic HILL iteration survives only because its test family is restricted
to poly-size circuits; that restriction is the priced atom. -/

/-- A finite PRG against ALL tests: stretching, with exactly uniform
pushforward (test expectations equal). -/
def FinitePRG (k m : ℕ) (g : (Fin k → Bool) → (Fin m → Bool)) : Prop :=
  k < m ∧ ∀ D : (Fin m → Bool) → Bool,
    (∑ x : Fin k → Bool, if D (g x) then 1 else 0) * 2 ^ m =
      (∑ y : Fin m → Bool, if D y then 1 else 0) * 2 ^ k

/-- **THE FINITE NO-GO (PROVED):** no deterministic finite generator stretches
AND is indistinguishable from uniform against every test. The support test
`D y = (y ∈ range g)` refutes it. -/
theorem no_finite_prg :
    ¬ ∃ (k m : ℕ) (g : (Fin k → Bool) → (Fin m → Bool)), FinitePRG k m g := by
  rintro ⟨k, m, g, hkm, hD⟩
  let D : (Fin m → Bool) → Bool := fun y => decide (y ∈ Finset.univ.image g)
  have hDall : ∀ x, D (g x) = true := by
    intro x
    simp [D]
  have hsumX : (∑ x : Fin k → Bool, if D (g x) then 1 else 0) = 2 ^ k := by
    simp [hDall]
  have hsumY : (∑ y : Fin m → Bool, if D y then 1 else 0) =
      (Finset.univ.image g).card := by
    simp [D]
  have hEq := hD D
  rw [hsumX, hsumY] at hEq
  rw [Nat.mul_comm (2 ^ k) (2 ^ m)] at hEq
  have hpos : 0 < 2 ^ k := pow_pos (by decide) k
  have h2 : 2 ^ m = (Finset.univ.image g).card :=
    Nat.eq_of_mul_eq_mul_right hpos hEq
  have hle : (Finset.univ.image g).card ≤ 2 ^ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k → Bool))) (f := g)
    simpa using this
  have hle2 : 2 ^ m ≤ 2 ^ k := by rw [h2]; exact hle
  have hmk : m ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle2
  omega

/-- The generator's output ensemble: the uniform seed pushed through `g`. -/
noncomputable def genOut (k m : ℕ → ℕ)
    (g : (n : ℕ) → (Fin (k n) → Bool) → (Fin (m n) → Bool)) :
    (n : ℕ) → PMF (Fin (m n) → Bool) :=
  fun n => (PMF.uniformFintype (Fin (k n) → Bool)).map (g n)

/-- The uniform output ensemble at the stretched width. -/
noncomputable def uniformOut (m : ℕ → ℕ) : (n : ℕ) → PMF (Fin (m n) → Bool) :=
  fun n => PMF.uniformFintype (Fin (m n) → Bool)

/-- The generator conclusion at spec grade: a length-stretching family whose
output ensemble is computationally indistinguishable from uniform. -/
def PRGExists : Prop :=
  ∃ (k m : ℕ → ℕ)
    (g : (n : ℕ) → (Fin (k n) → Bool) → (Fin (m n) → Bool)),
    (∀ n, k n < m n) ∧
    Computability.ComputationallyIndistinguishable (genOut k m g) (uniformOut m)

/-- The one-way premise at the corpus's formal grade. -/
def OWFExists : Prop :=
  ∃ f : List Bool → List Bool, PaperLib.Computability.IsAverageCaseOneWay f

/-- **THE PRICED ATOM: HILL'S PSEUDOENTROPY-TO-PSEUDORANDOMNESS ITERATION.**
From a one-way function to a pseudorandom generator. The toy above certifies
the exact pseudoentropy identity per block and its `k`-fold product; it cannot
certify this atom because the finite all-tests version is refuted
(`no_finite_prg`) and the asymptotic proof needs the poly-size test restriction,
the entropy accumulation and the iteration - none of which is in the upstream
closure. Stated, never proved here. -/
def HillIteration : Prop := OWFExists → PRGExists

/-- The pre-registered refuter of the atom: a one-way function together with
the failure of any PRG. A proof of this is a banked negative for HILL. -/
def HillIterationRefuter : Prop := OWFExists ∧ ¬ PRGExists

/-- **THE REFUTER LINK (PROVED):** a refuter refutes the atom. -/
theorem refuter_refutes (h : HillIterationRefuter) : ¬ HillIteration :=
  fun hh => h.2 (hh h.1)

/-! ### 7. THE UPSTREAM CONSUMPTION (at the upstream's grade, never merged)

The GLM dense-measure core and the statistical-distance bridge, consumed as
data on the smallest toy carrier. Nothing is re-derived. -/

/-- The spec's dense-measure predicate is the upstream
`PaperLib.Complexity.IsDenseMeasure`. -/
abbrev SpecDenseMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (δ : ℝ) (μ : (α → Bool) → ℝ) : Prop :=
  PaperLib.Complexity.IsDenseMeasure δ μ

theorem specDenseMeasure_iff {α : Type*} [Fintype α] [DecidableEq α]
    (δ : ℝ) (μ : (α → Bool) → ℝ) :
    SpecDenseMeasure δ μ ↔ PaperLib.Complexity.IsDenseMeasure δ μ := Iff.rfl

/-- **THE GLM DENSE-MEASURE TOY (PROVED - upstream consumption):** on the
2-bit space, the uniform weight `1/2` is `1/2`-dense and its total mass is at
least `1/2 * 4 = 2`. -/
theorem denseMeasure_toy :
    (1 / 2 : ℝ) * (Fintype.card (Fin 2 → Bool) : ℝ) ≤
      ∑ _x : Fin 2 → Bool, (1 / 2 : ℝ) :=
  PaperLib.Complexity.IsDenseMeasure.sum_ge
    (PaperLib.Complexity.isDenseMeasure_uniform (by norm_num) (by norm_num))

/-- **THE DISTANCE BRIDGE (PROVED - upstream consumption):** the corridor's
`statisticalDistance` is the PMF metric `dist`, on the toy carrier. -/
theorem toy_distance_bridge (P Q : PMF (Fin 2)) :
    Computability.statisticalDistance P Q = dist P Q :=
  PaperLib.Computability.Complexity.statisticalDistance_eq_dist P Q

/-! ### 8. THE SPECIFICATION'S TOY SOUNDNESS (the capstone) -/

/-- **THE TOY-SOUNDNESS OBJECT:** the exact-count faces simultaneously
inhabited - the fibre counts, the hardcore exactness, the injective next block,
the one-block indistinguishability, the universal hash collisions, and the
`k`-fold iteration identity. -/
def ToyHillSound : Prop :=
  (∀ y : V, pushCount lossy y = 2) ∧
  (∀ p : V → Bool, (Finset.univ.filter fun x : W => p (lossy x) = b x).card = 4) ∧
  Function.Injective realNext ∧
  (∀ i : Fin 8, 2 * (∑ x : W, if candDist i (realNext x) then 1 else 0) =
    ∑ z : W × Bool, if candDist i z then 1 else 0) ∧
  (∀ x y : W, x ≠ y →
    (Finset.univ.filter fun s : W => dotBit s x = dotBit s y).card = 4) ∧
  (∀ (k : ℕ) (c : Fin k → Fin 8),
    2 ^ k * (∑ x : Fin k → W,
      if (∀ i, candDist (c i) (realNext (x i))) then 1 else 0) =
      ∑ z : Fin k → W × Bool, if (∀ i, candDist (c i) (z i)) then 1 else 0)

/-- **THE CAPSTONE (PROVED):** the toy HILL instance is non-vacuous and runs -
every count exact, every face inhabited. This certifies the SPECIFICATION (the
real atom is a priced extension of a shape that is inhabited at toy scale),
never the real crossing: the filters remain filters. -/
theorem toyHill_sound : ToyHillSound :=
  ⟨lossy_fibre, hardcore_exact, realNext_injective, candDist_indist, dotBit_collision,
    iterated_indist⟩

/-! ### 9. THE NAMED GAPS AND PRICES (remarks - never claimed)

(a) THE ITERATION (the priced atom): `HillIteration`. The toy proves the exact
    per-block pseudoentropy identity and its `k`-fold product; the step from
    pseudoentropy to pseudorandomness at the asymptotic grade is not in the
    upstream closure and is priced, never faked.
(b) THE FINITE BOUNDARY: `no_finite_prg` is the banked negative - any toy PRG
    against ALL tests is impossible, so the toy honestly certifies
    pseudoentropy only. The real theorem must restrict the test family.
(c) THE HASH AT GENERAL PARAMETERS: the exact universality of `dotBit` is a
    finite instance; the general Leftover Hash Lemma over arbitrary sources
    is upstream (`PaperLib.InformationTheory`), not re-derived here.
(d) THE REAL ADVERSARY: the finite families `candInv`, `candPred`, `candDist`
    UNDER-represent all poly-time machines; the inverse-table boundary is
    exhibited to show exactly what they miss.
(e) THE TWO-GRADE DISCIPLINE: no theorem here claims P = NP, P != NP, or that
    any one-way function, PRG or PRF exists. Circle.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited) -/

#print axioms sum_pushCount
#print axioms pushCount_le_one
#print axioms perm_left_inv
#print axioms perm_right_inv
#print axioms perm_injective
#print axioms lossy_fibre
#print axioms lossy_b_fibre
#print axioms no_inverse_lossy
#print axioms oneWay_toy
#print axioms hardcore_exact
#print axioms hardcore_bound
#print axioms hardcore_advantage_zero
#print axioms hardcore_toy
#print axioms invTable_predicts
#print axioms invTable_perfect
#print axioms invTable_outside
#print axioms dotBit_zero
#print axioms dotBit_collision
#print axioms dotBit_balance_true
#print axioms dotBit_balance_false
#print axioms dotBit_universal
#print axioms realNext_injective
#print axioms realCount_le_one
#print axioms sum_realCount
#print axioms sum_pseudo_one_block
#print axioms productMap_injective
#print axioms realCountK_le_one
#print axioms sum_realCountK
#print axioms sum_pseudoCountK
#print axioms mass_gap
#print axioms candDist_indist
#print axioms dStar_real
#print axioms dStar_uniform
#print axioms dStar_separates
#print axioms dStar_outside
#print axioms product_indist
#print axioms iterated_indist
#print axioms statDist_real_uniform_num
#print axioms no_finite_prg
#print axioms refuter_refutes
#print axioms specDenseMeasure_iff
#print axioms denseMeasure_toy
#print axioms toy_distance_bridge
#print axioms toyHill_sound

#check @ToyHillSound
#check @HillIteration
#check @HillIterationRefuter
#check @FinitePRG
#check @IsUniversalHash
#check @realCountK
#check @product_indist

end ToyHill
