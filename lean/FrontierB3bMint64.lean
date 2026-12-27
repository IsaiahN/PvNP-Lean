/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_64 (Tier B→C
  boundary — `UnspendableTollOverflow`: the general traceless toll-overflow
  claim).

  SOURCE CHAIN (read first, per brief):
  * `FrontierB3bMint62.lean`: S8 cluster — `SpendableLevel`, flat-gradient
    unspendability (`flatGradient_unspendable`), `toll_overflow_singleton`,
    `toll_overflow_of_injective`, `unspendableTollOverflow_id`, and the named
    field `UnspendableTollOverflow` (there left as NOT discharged, on the
    grounds that the general traceless claim needs the banked rank data).
  * `FrontierB3bMint61.lean`: tier operators (energy/gradient/toll) and the
    exchange rule; `FlatSpectrum`, `gradSignal_eq_zero_iff`,
    `gradSignal_pos_of_exists`, and `RemainingField_FlatSpectrumNoPolyBond`.
  * `FrontierB3bMint45.lean`: bond/certificate substrate (`BondCert`,
    `PolyBond`, `CertSound`, `CountVecs`, `layerCost`, `state_poly_size`,
    `singletonCert_not_polyBond`, `cube_lt_two_pow`).
  * `papers/loop_frontierb3b_mint_62.md`.

  WHAT THIS FILE DISCHARGES (0 sorryAx, trio axioms; no True-trivial):

  1. THE MODEL-SIDE CLOSURE. The key step: Mint62's `UnspendableTollOverflow`
     hypothesis — *every* sound certificate has injective blockCounts — plus
     Mint61's `FlatSpectrum` (every sound certificate has gradSignal 0) are
     EQUIVALENT: a non-injective blockCounts map forces two fibers of
     different size (the all-zero fiber, of size exactly 1, and the fiber
     with two preimages, of size ≥ 2), hence gradSignal > 0; and injective
     blockCounts forces every fiber to have size exactly 1, hence
     gradSignal = 0. So flat-spectrum (Mint61's traceless) = traceless-
     separated (Mint62's traceless), in-model, unconditionally:
     `tracelessSeparated_iff_flatSpectrum`. Mint62's named field was already
     provable from the fiber counting — `unspendableTollOverflow_discharged`
     discharges `Mint62.UnspendableTollOverflow` verbatim.

  2. (a) CERTIFICATE-FOR-EFFECT: any sound certificate for a traceless
     (flat/separated) read map has exactly `2^n` count vectors (atoms) —
     hence ≥ 2^{n/2} (`atoms_ge_of_traceless`, and `2^n ≤ certSize`). This
     is the 2^n-strength form of the 2^{n/2}-style atoms requirement; the
     THEOREM quantifies over the banked hypothesis, with dial_68's rank
     measurement (ORTH layer-1 rank 2^{n/2}, min bond 2^{Θ(n)}, Python exact
     computation) as the Python-side evidence that traceless/orthogonal read
     maps satisfy the hypothesis. (Note: dial_68's 2^{n/2} measurement is
     strictly weaker than the 2^n the model forces — the model cannot reach
     the rank question, and does not need it: any bottom wiring in the
     separated class is already at the full exponential.)

  3. (b) TOLL-OVERFLOW FROM IT: for every fixed K, eventually (n ≥ N_K) the
     toll exceeds (n+1)^K for every sound certificate of a traceless read
     map (`traceless_toll_overflow_all_K`, `traceless_not_poly_all_K`), via
     the exponential-dominates-polynomial existence lemma
     `exists_pow_lt_two_pow` (and its half-exponent form for the banked
     rank core).

  4. NAMED CORE (`UnspendableTollOverflow_core`): dial_68's quantitative
     content in model terms — `BankedMinBond`: every sound certificate has
     ≥ 2^{n/2} atoms. Admissibility is proved (separated ⟹ BankedMinBond,
     indeed with 2^n), and the core reduction — BankedMinBond ⟹ no poly
     bond at any K, toll overflow — is DISCHARGED
     (`unspendableTollOverflow_core`). The genuinely remaining step is the
     banked→model identification: the dial_68 ORTH family (banked_orth_
     traceless.md, W1W1ᵀ = nI) instantiates BankedMinBond — Python-side
     rank data not present as Lean oleans in this loop. That identification
     is the open Tier-B field carried below; no false named field is left:
     the core as a Lean proposition is proved.

  5. REFUTATION APPENDIX (counterexample branch, checked): Mint61's
     `RemainingField_FlatSpectrumNoPolyBond 3`, stated for ALL `a` with no
     nontriviality floor, is FALSE: at `a = 2` the identity read map is
     `FlatSpectrum` yet carries a poly sound certificate (the singleton
     bond, certSize 12 ≤ 3^3). The corrected hypothesis (n ≥ 16, or the
     separated hypothesis) is what Mint62/Mint64 deliver — the floor is
     load-bearing, not decorative.

  No P=NP / P!=NP claim. Imports: in-repo `FrontierB3bMint61`,
  `FrontierB3bMint62` (oleans built first via the slot).
-/
import FrontierB3bMint61
import FrontierB3bMint62

namespace FrontierB3bMint

namespace Mint64

open Mint45 Mint61 Finset

/-! ## 1. Exponential dominates polynomial (the ∀K engine) -/

/-- One binomial term is at most the whole row sum. -/
theorem choose_le_two_pow (n k : Nat) (hk : k ≤ n) : n.choose k ≤ 2 ^ n := by
  have h : n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at h
  exact h

/-- Binomial doubling step: `(m+1)^K ≤ 2·m^K` once `m` is at least the
    (K+1)-st binomial scale. The j = top term is `m^K..1` and the remaining
    K terms are each ≤ 2^(K+1)·m^K, with total ≤ m^(K+1) under the bound. -/
theorem succ_pow_le_two_mul_pow {K : Nat} {m : Nat} (hm : 2 ^ (K + 1) * (K + 1) ≤ m) :
    (m + 1) ^ (K + 1) ≤ 2 * m ^ (K + 1) := by
  rcases K with _ | K
  · have hm' : 2 ≤ m := by simpa using hm
    simp only [zero_add, pow_one]
    omega
  · have hm1 : 1 ≤ m := by
      have hpos : 0 < 2 ^ (K + 1 + 1) * (K + 1 + 1) :=
        Nat.mul_pos (pow_pos (by norm_num) _) (by omega)
      omega
    have hexp := add_pow m 1 (K + 2)
    rw [Finset.sum_range_succ] at hexp
    simp only [Nat.cast_id, Nat.sub_self, one_pow, Nat.choose_self, mul_one] at hexp
    have hrest : (∑ j ∈ Finset.range (K + 2), m ^ j * (K + 2).choose j) ≤ m ^ (K + 2) := by
      have hterm : ∀ j ∈ Finset.range (K + 2),
          m ^ j * (K + 2).choose j ≤ m ^ (K + 1) * 2 ^ (K + 2) := by
        intro j hj
        have hjK : j < K + 2 := Finset.mem_range.mp hj
        have hch : (K + 2).choose j ≤ 2 ^ (K + 2) := choose_le_two_pow (K + 2) j (by omega)
        have hpow : m ^ j ≤ m ^ (K + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact (Nat.mul_le_mul_left _ hch).trans (Nat.mul_le_mul_right _ hpow)
      calc _ ≤ ∑ j ∈ Finset.range (K + 2), (m ^ (K + 1) * 2 ^ (K + 2)) :=
            Finset.sum_le_sum hterm
        _ = (K + 2) * (m ^ (K + 1) * 2 ^ (K + 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
        _ = m ^ (K + 1) * ((K + 2) * 2 ^ (K + 2)) := by ring
        _ ≤ m ^ (K + 1) * m := Nat.mul_le_mul_left _
            (show (K + 2) * 2 ^ (K + 2) ≤ m from by rw [Nat.mul_comm]; exact hm)
        _ = m ^ (K + 2) := (pow_succ m (K + 1)).symm
    show (m + 1) ^ (K + 2) ≤ 2 * m ^ (K + 2)
    rw [hexp]
    omega

theorem two_mul_add_two_le (K : Nat) : 2 * K + 2 ≤ 3 * 4 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    have e : (4 : Nat) ^ (K + 1) = 4 * 4 ^ K := by ring
    have h1 : 1 ≤ 4 ^ K := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero K (by norm_num))
    rw [e]
    omega

theorem sq_add_lt_four_pow (K : Nat) : K ^ 2 + K < 4 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    have e : (4 : Nat) ^ (K + 1) = 4 * 4 ^ K := by ring
    have h : (K + 1) ^ 2 + (K + 1) = (K ^ 2 + K) + (2 * K + 2) := by ring
    have h2 := two_mul_add_two_le K
    rw [e, h]
    omega

theorem four_mul_lt_four_pow_succ (K : Nat) : 4 * K ^ 2 + 3 * K < 4 ^ (K + 1) := by
  have h := sq_add_lt_four_pow K
  have e : (4 : Nat) ^ (K + 1) = 4 ^ K * 4 := pow_succ 4 K
  rw [e]
  omega

/-- (n+1)^K < 2^n eventually, for every fixed K. Base via the crude chain
    `(N₀+1)^K ≤ 2^{4e²+3e}` at `N₀ = 4^{e+1}·(e+1)²` (e = K+1); step via
    the binomial doubling bound. -/
theorem exists_pow_lt_two_pow (K : Nat) : ∃ N, ∀ n ≥ N, (n + 1) ^ K < 2 ^ n := by
  rcases K with _ | K
  · refine ⟨1, fun n hn => ?_⟩
    have h1 : (2 : ℕ) ≤ 2 ^ n := by
      calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := pow_le_pow_right (by norm_num) hn
    show (1 : Nat) < 2 ^ n
    omega
  · refine ⟨4 ^ (K + 2) * (K + 2) ^ 2, fun n => ?_⟩
    intro hn
    have hsq2 : K + 2 ≤ 2 ^ (K + 1) := (K + 1).lt_two_pow_self
    have hbase : (4 ^ (K + 2) * (K + 2) ^ 2 + 1) ^ (K + 1)
        ≤ 2 ^ (4 * (K + 1) ^ 2 + 3 * (K + 1)) := by
      have h4 : (4 : ℕ) ^ ((K + 2) * (K + 1)) = 2 ^ (2 * ((K + 2) * (K + 1))) := by
        rw [show (4 : ℕ) = 2 ^ 2 from by norm_num, ← pow_mul]
      have hN₀ : 0 < 4 ^ (K + 2) * (K + 2) ^ 2 :=
        Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by omega) _)
      calc (4 ^ (K + 2) * (K + 2) ^ 2 + 1) ^ (K + 1)
          ≤ (2 * (4 ^ (K + 2) * (K + 2) ^ 2)) ^ (K + 1) :=
            Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (K + 1) * ((4 ^ (K + 2)) ^ (K + 1) * ((K + 2) ^ 2) ^ (K + 1)) := by
            rw [mul_pow, mul_pow]
        _ = 2 ^ (K + 1) * (2 ^ (2 * ((K + 2) * (K + 1))) * (K + 2) ^ (2 * (K + 1))) := by
            congr 1
            rw [← pow_mul, ← pow_mul, h4]
        _ ≤ 2 ^ (K + 1) * (2 ^ (2 * ((K + 2) * (K + 1))) * (2 ^ (K + 1)) ^ (2 * (K + 1))) := by
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq2 _))
        _ = 2 ^ (4 * (K + 1) ^ 2 + 3 * (K + 1)) := by
            have hexp : (K + 1) + (2 * ((K + 2) * (K + 1)) + (K + 1) * (2 * (K + 1)))
                = 4 * (K + 1) ^ 2 + 3 * (K + 1) := by ring
            rw [← pow_mul, ← pow_add, ← pow_add, hexp]
    have hlt : 4 * (K + 1) ^ 2 + 3 * (K + 1) < 4 ^ (K + 2) * (K + 2) ^ 2 :=
      lt_of_lt_of_le (four_mul_lt_four_pow_succ (K + 1))
        (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    induction n, hn using Nat.le_induction with
    | base =>
      calc (4 ^ (K + 2) * (K + 2) ^ 2 + 1) ^ (K + 1) ≤ 2 ^ (4 * (K + 1) ^ 2 + 3 * (K + 1)) := hbase
        _ < 2 ^ (4 ^ (K + 2) * (K + 2) ^ 2) := Nat.pow_lt_pow_right (by norm_num) hlt
    | succ n hn ih =>
      have hstep := succ_pow_le_two_mul_pow (K := K) (m := n + 1) (by
        have h1 : 2 ^ (K + 1) ≤ 4 ^ (K + 2) :=
          Nat.le_trans (pow_le_pow_right (by norm_num : (1 : ℕ) ≤ 2) (by omega))
            (Nat.pow_le_pow_left (by norm_num : (2 : ℕ) ≤ 4) (K + 2))
        have h2 : K + 1 ≤ (K + 2) ^ 2 :=
          Nat.le_trans (by omega : K + 1 ≤ K + 2)
            (by rw [pow_two]; exact Nat.le_mul_of_pos_right (K + 2) (by omega))
        have hN₀ : 2 ^ (K + 1) * (K + 1) ≤ 4 ^ (K + 2) * (K + 2) ^ 2 :=
          (Nat.mul_le_mul_left _ h2).trans (Nat.mul_le_mul_right _ h1)
        omega)
      have h2n : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      omega

/-- Half-exponent form: (n+1)^K < 2^{n/2} eventually — the dial_68 rank
    scale genuinely beats every polynomial budget. -/
theorem exists_pow_lt_two_pow_half (K : Nat) : ∃ N, ∀ n ≥ N, (n + 1) ^ K < 2 ^ (n / 2) := by
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_two_pow (K + 1)
  refine ⟨max (2 * N₁) (2 ^ (K + 1)), fun n hn => ?_⟩
  have hmd : n / 2 ≥ N₁ := by omega
  have hpow : (n / 2 + 1) ^ (K + 1) < 2 ^ (n / 2) := hN₁ (n / 2) hmd
  have hn2 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
  have hle : (n + 1) ^ K ≤ 2 ^ K * (n / 2 + 1) ^ K := by
    calc (n + 1) ^ K ≤ (2 * (n / 2 + 1)) ^ K := Nat.pow_le_pow_left hn2 K
      _ = 2 ^ K * (n / 2 + 1) ^ K := mul_pow 2 _ K
  have hge : 2 ^ K * (n / 2 + 1) ^ K < 2 ^ (n / 2) := by
    calc 2 ^ K * (n / 2 + 1) ^ K ≤ (n / 2 + 1) * (n / 2 + 1) ^ K :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (n / 2 + 1) ^ (K + 1) := by rw [pow_succ]; ring
      _ < 2 ^ (n / 2) := hpow
  omega

/-! ## 2. Certificate-for-effect: traceless atoms are the whole cube -/

/-- An injective bond-count map realizes all `2^a` count vectors. -/
theorem countVecs_card_eq_two_pow {a : Nat} {c : BondCert a}
    (h : Function.Injective (blockCounts c)) : (CountVecs c).card = 2 ^ a := by
  classical
  unfold CountVecs
  rw [Finset.card_image_of_injective _ h, Finset.card_univ]
  simp

theorem certSize_ge_two_pow_of_injective {a : Nat} {c : BondCert a}
    (h : Function.Injective (blockCounts c)) : 2 ^ a ≤ c.certSize :=
  (countVecs_card_eq_two_pow h).ge.trans (state_poly_size c)

/-- **Traceless, model-side**: no additive summary survives the bottom wiring —
    every sound certificate is injective on the cube. Mint62's `UnspendableTollOverflow`
    hypothesis is exactly this predicate. -/
def TracelessSeparated (n : Nat) (f : Cube n -> Cube n) : Prop :=
  ∀ c : BondCert n, CertSound c f -> Function.Injective (blockCounts c)

/-- Every fiber of an injective bond is a singleton. -/
theorem fiberCard_eq_one_of_injective {a : Nat} {c : BondCert a}
    (h : Function.Injective (blockCounts c)) (ct : Fin c.numBlocks -> Nat)
    (hct : ct ∈ CountVecs c) : fiberCard c ct = 1 := by
  unfold fiberCard
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hct
  have hsub : (Finset.univ.filter (fun z => blockCounts c z = ct)) ⊆ {x} := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.mem_singleton]
    apply h
    rw [hz, hx]
  have hxmem : x ∈ Finset.univ.filter (fun z => blockCounts c z = ct) := by
    simp [hx]
  apply le_antisymm
  · calc (Finset.univ.filter (fun z => blockCounts c z = ct)).card
        ≤ ({x} : Finset (Cube a)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton x
  · exact Finset.one_le_card.mpr ⟨x, hxmem⟩

/-- The all-zero fiber has exactly one element (the all-false cube point). -/
theorem fiberCard_zero {a : Nat} (c : BondCert a) :
    fiberCard c (blockCounts c (fun _ => false)) = 1 := by
  unfold fiberCard
  have hset : (Finset.univ.filter (fun z => blockCounts c z = blockCounts c (fun _ => false)))
      = {fun _ => false} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hz
      funext i
      have hz0 : blockCounts c (fun _ => false) (c.assign i) = 0 := by
        unfold blockCounts
        simp
      have h1 : blockCounts c z (c.assign i) = 0 := by
        rw [congrFun hz (c.assign i), hz0]
      unfold blockCounts at h1
      have h1' := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i' _ => Nat.zero_le (if c.assign i' = c.assign i then (if z i' then 1 else 0) else 0))).mp
        h1 i (Finset.mem_univ i)
      by_cases hzi : z i
      · simp [hzi] at h1'
      · simp [hzi]
    · intro hz
      rw [hz]
  rw [hset, Finset.card_singleton]

/-- Flat bond ⟹ injective counts: a collapsed count vector forces a fiber of
    size ≥ 2, but the all-zero fiber has size exactly 1, so the gradient
    signal is positive. This is the fiber-counting step Mint62 left open. -/
theorem gradSignal_eq_zero_injective {a : Nat} {c : BondCert a} (h : gradSignal c = 0) :
    Function.Injective (blockCounts c) := by
  by_contra hninj
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y, blockCounts c x = blockCounts c y ∧ x ≠ y := by
    by_contra hcon
    apply hninj
    intro a b hab
    by_contra habne
    exact hcon ⟨a, b, hab, habne⟩
  have hmem1 : blockCounts c (fun _ => false) ∈ CountVecs c :=
    Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩
  have hmem2 : blockCounts c x ∈ CountVecs c :=
    Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have hcard1 : fiberCard c (blockCounts c (fun _ => false)) = 1 := fiberCard_zero c
  have hcard2 : 2 ≤ fiberCard c (blockCounts c x) := by
    unfold fiberCard
    have hsub : ({x, y} : Finset (Cube a))
        ⊆ Finset.univ.filter (fun z => blockCounts c z = blockCounts c x) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hxy.symm
    calc 2 = ({x, y} : Finset (Cube a)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hpos : 0 < gradSignal c := gradSignal_pos_of_exists c _ _ hmem1 hmem2 (by omega)
  omega

/-- Flat-spectrum (Mint61's traceless) ⟹ separated (Mint62's traceless). -/
theorem tracelessSeparated_of_flatSpectrum {n : Nat} {f : Cube n -> Cube n}
    (h : FlatSpectrum f) : TracelessSeparated n f :=
  fun c hc => gradSignal_eq_zero_injective (h c hc)

/-- Separated ⟹ flat-spectrum. The two model-side notions of traceless coincide. -/
theorem flatSpectrum_of_tracelessSeparated {n : Nat} {f : Cube n -> Cube n}
    (h : TracelessSeparated n f) : FlatSpectrum f := by
  intro c hc
  rw [gradSignal_eq_zero_iff]
  intro ct hct du hdu
  rw [fiberCard_eq_one_of_injective (h c hc) ct hct, fiberCard_eq_one_of_injective (h c hc) du hdu]

/-- The equivalence: flat-spectrum = traceless-separated. -/
theorem tracelessSeparated_iff_flatSpectrum {n : Nat} {f : Cube n -> Cube n} :
    TracelessSeparated n f ↔ FlatSpectrum f :=
  ⟨flatSpectrum_of_tracelessSeparated, tracelessSeparated_of_flatSpectrum⟩

/-- Admissibility of the separated hypothesis: the identity (zero structure)
    is separated — the hypothesis is inhabited and not vacuous. -/
theorem tracelessSeparated_of_injective {n : Nat} {f : Cube n -> Cube n}
    (hf : Function.Injective f) : TracelessSeparated n f := by
  intro c hc x y hxy
  obtain ⟨F, hF⟩ := hc
  have h1 : f x = f y := by rw [hF x, hF y, hxy]
  exact hf h1

theorem tracelessSeparated_id (n : Nat) : TracelessSeparated n (id : Cube n -> Cube n) :=
  tracelessSeparated_of_injective Function.injective_id

/-- (a) CERTIFICATE-FOR-EFFECT: a traceless read map needs full-cube atoms
    (≥ 2^{n/2}, indeed = 2^n) from every sound certificate. -/
theorem atoms_ge_of_traceless {n : Nat} {f : Cube n -> Cube n} (h : TracelessSeparated n f)
    (c : BondCert n) (hc : CertSound c f) : 2 ^ (n / 2) ≤ (CountVecs c).card := by
  rw [countVecs_card_eq_two_pow (h c hc)]
  exact pow_le_pow_right (by norm_num : (1 : ℕ) ≤ 2) (by omega)

theorem certSize_ge_two_pow_of_traceless {n : Nat} {f : Cube n -> Cube n}
    (h : TracelessSeparated n f) (c : BondCert n) (hc : CertSound c f) : 2 ^ n ≤ c.certSize :=
  certSize_ge_two_pow_of_injective (h c hc)

/-! ## 3. Toll overflow -/

theorem not_poly_of_traceless {n K : Nat} {f : Cube n -> Cube n} (h : TracelessSeparated n f)
    (c : BondCert n) (hc : CertSound c f) (hK : (n + 1) ^ K < 2 ^ n) : ¬ PolyBond c K := by
  intro hpoly
  have h1 := certSize_ge_two_pow_of_traceless h c hc
  have h2 : c.certSize ≤ (n + 1) ^ K := hpoly
  omega

/-- (b) TOLL-OVERFLOW, EVERY K: past a K-dependent threshold, the toll of every
    sound certificate of a traceless read map exceeds (n+1)^K. -/
theorem traceless_toll_overflow_all_K : ∀ (K : Nat), ∃ N, ∀ n ≥ N, ∀ (f : Cube n -> Cube n),
    TracelessSeparated n f -> ∀ (c : BondCert n), CertSound c f -> (n + 1) ^ K < Mint45.layerCost c := by
  intro K
  obtain ⟨N, hN⟩ := exists_pow_lt_two_pow K
  refine ⟨N, fun n hn f hf c hc => ?_⟩
  unfold Mint45.layerCost
  rw [countVecs_card_eq_two_pow (hf c hc)]
  calc (n + 1) ^ K < 2 ^ n := hN n hn
    _ ≤ 2 ^ n * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)

theorem traceless_not_poly_all_K : ∀ (K : Nat), ∃ N, ∀ n ≥ N, ∀ (f : Cube n -> Cube n),
    TracelessSeparated n f -> ∀ (c : BondCert n), CertSound c f -> ¬ PolyBond c K := by
  intro K
  obtain ⟨N, hN⟩ := exists_pow_lt_two_pow K
  exact ⟨N, fun n hn f hf c hc => not_poly_of_traceless hf c hc (hN n hn)⟩

/-- Mint62's named field, discharged: it is the K = 3, n ≥ 16 case of the
    separated bound above. -/
theorem unspendableTollOverflow_discharged : Mint62.UnspendableTollOverflow := by
  intro n hn f h c hc
  have hsep : TracelessSeparated n f := fun c' hc' x y hxy => h c' hc' x y hxy
  exact not_poly_of_traceless hsep c hc (Mint45.cube_lt_two_pow n hn)

/-! ## 4. The named core: dial_68's banked rank measurement as hypothesis -/

/-- **Banked min-bond** (dial_68 in model terms): the traceless bottom wiring
    has rank ≥ 2^{n/2} — every sound certificate carries ≥ 2^{n/2} count
    vectors (atoms). Python-side evidence: `banked_orth_traceless.md`,
    ORTH/Hadamard with W1W1ᵀ = nI; MODEL-side admissible content: this is
    the checkable form of "min bond 2^{Θ(n)}" the certificate counting sees. -/
def BankedMinBond (n : Nat) (f : Cube n -> Cube n) : Prop :=
  ∀ c : BondCert n, CertSound c f -> 2 ^ (n / 2) ≤ (CountVecs c).card

/-- Admissibility: separated (traceless) maps carry the banked 2^{n/2} atoms
    — in fact the full 2^n. -/
theorem bankedMinBond_of_tracelessSeparated {n : Nat} {f : Cube n -> Cube n}
    (h : TracelessSeparated n f) : BankedMinBond n f :=
  fun c hc => atoms_ge_of_traceless h c hc

/-- **NAMED CORE — `UnspendableTollOverflow_core`**: at the banked dial_68
    rank scale (≥ 2^{n/2} atoms), the toll exceeds every polynomial budget
    (n+1)^K eventually. This is the quantitative kernel of the general
    traceless claim, and it is discharged. The step that remains open (open
    Tier-B field, not named here) is the banked→model identification: the
    Python rank computation instantiated for the ORTH/Hadamard read maps as
    `BankedMinBond` — `MeasureIcon`-level data not available as Lean oleans
    in this loop. -/
def UnspendableTollOverflow_core : Prop :=
  ∀ (K : Nat), ∃ N, ∀ n ≥ N, ∀ (f : Cube n -> Cube n), BankedMinBond n f ->
    ∀ (c : BondCert n), CertSound c f -> ¬ PolyBond c K

theorem unspendableTollOverflow_core : UnspendableTollOverflow_core := by
  intro K
  obtain ⟨N, hN⟩ := exists_pow_lt_two_pow_half K
  refine ⟨N, fun n hn f hf c hc hpoly => ?_⟩
  have h1 : 2 ^ (n / 2) ≤ c.certSize := (hf c hc).trans (state_poly_size c)
  have h2 : c.certSize ≤ (n + 1) ^ K := hpoly
  have h3 : (n + 1) ^ K < 2 ^ (n / 2) := hN n hn
  omega

/-! ## 5. Counterexample branch (checked): the floor is load-bearing -/

theorem flatSpectrum_id (n : Nat) : FlatSpectrum (id : Cube n -> Cube n) :=
  flatSpectrum_of_tracelessSeparated (tracelessSeparated_id n)

theorem singletonCert_two_poly : PolyBond (singletonCert 2) 3 := by
  unfold PolyBond
  rw [singletonCert_certSize]
  norm_num

theorem singletonCert_sound_id (n : Nat) :
    CertSound (singletonCert n) (id : Cube n -> Cube n) := by
  refine ⟨fun ct j => decide (ct j ≠ 0), fun x => ?_⟩
  funext j
  rw [blockCounts_singleton]
  by_cases hj : x j <;> simp [hj]

/-- Mint61's `RemainingField_FlatSpectrumNoPolyBond 3` as stated, for ALL `a`
    with no nontriviality floor, is REFUTED: the identity on 2 wires is
    flat-spectrum yet has the poly singleton certificate. Witness:
    `a = 2`, `f = id`, `c = singletonCert 2`. Corrected hypothesis:
    the bound holds with the floor n ≥ 16 (or under the separated
    hypothesis) — which is what `unspendableTollOverflow_discharged`
    delivers. -/
theorem mint61_remaining_field_refuted : ¬ Mint61.RemainingField_FlatSpectrumNoPolyBond 3 := by
  intro h
  have h' := h 2 (id : Cube 2 -> Cube 2) (flatSpectrum_id 2)
  exact h' ⟨singletonCert 2, singletonCert_sound_id 2, singletonCert_two_poly⟩

/-- Verdict record: Mint62's field discharged; flat-spectrum = separated; the
    unfloored Mint61 field refuted; the banked-rank core discharged. -/
theorem mint64_verdict :
    Mint62.UnspendableTollOverflow ∧
    (∀ n : Nat, FlatSpectrum (id : Cube n -> Cube n)) ∧
    ¬ Mint61.RemainingField_FlatSpectrumNoPolyBond 3 ∧
    UnspendableTollOverflow_core :=
  ⟨unspendableTollOverflow_discharged, flatSpectrum_id, mint61_remaining_field_refuted,
    unspendableTollOverflow_core⟩

#print axioms choose_le_two_pow
#print axioms succ_pow_le_two_mul_pow
#print axioms two_mul_add_two_le
#print axioms sq_add_lt_four_pow
#print axioms four_mul_lt_four_pow_succ
#print axioms exists_pow_lt_two_pow
#print axioms exists_pow_lt_two_pow_half
#print axioms countVecs_card_eq_two_pow
#print axioms certSize_ge_two_pow_of_injective
#print axioms fiberCard_eq_one_of_injective
#print axioms fiberCard_zero
#print axioms gradSignal_eq_zero_injective
#print axioms tracelessSeparated_of_flatSpectrum
#print axioms flatSpectrum_of_tracelessSeparated
#print axioms tracelessSeparated_iff_flatSpectrum
#print axioms tracelessSeparated_of_injective
#print axioms atoms_ge_of_traceless
#print axioms certSize_ge_two_pow_of_traceless
#print axioms not_poly_of_traceless
#print axioms traceless_toll_overflow_all_K
#print axioms traceless_not_poly_all_K
#print axioms unspendableTollOverflow_discharged
#print axioms bankedMinBond_of_tracelessSeparated
#print axioms unspendableTollOverflow_core
#print axioms flatSpectrum_id
#print axioms singletonCert_two_poly
#print axioms singletonCert_sound_id
#print axioms mint61_remaining_field_refuted
#print axioms mint64_verdict

end Mint64

end FrontierB3bMint
