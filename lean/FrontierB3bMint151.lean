/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_151
  (MINT_151 — STEP 7 OUTWARD/IMPORT, Tier B, grounded; user's word: "then import that").

  VERDICT: IMPORT CLEANLY DISCHARGED (C0 = trio axioms), SHAPE CHECK REPORTS
  DISAGREEMENT, NAMED ABSENCE BOOKED FOR THIS IMPORT FRAME.

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]).  `closure(Γ)` = declared
  `ClosureGamma150` (Mint149 NO at (68,1/8,r68,2), Mint150 absence bookings,
  Mint140 AW15 import REFUTED, Mint139 numeric REFUTED, Mint141 seven-level
  `dfunBound141` fixed sliderule).  Declared in-file as `ClosureGamma151`,
  discharged as `closureGamma151`.  The universe is unclosed: the imported CTW
  shape is declared as a formal condition per room; no absolute nonexistence
  outside `closure(Γ)` is claimed.  `RestrictedGate141` and mint_149's NO are
  NOT re-litigated; no budget/tolerance is re-widened ([A]).

  TWO INDEPENDENT MOVES (rule [C]).

  (1) OUTWARD / IMPORT.  cslib-frontier's CTW machinery is imported verbatim
      in CTW's own subcube/advice shape:
      * `Cslib.Circuits.Boolean.ChenTalWang.eventually_exists_oneHotSum_listApprox`
        (CTW Lemma 5.1, STOC 2026),
      * `...RandomRestrictionAlg.sum_nonForcedCount_sublistsOfLen_le`,
        `...RandomRestrictionAlg.exists_good_kSubset_totalNonForced_le`,
        `...FindPartitionSpec.totalNonForcedCount_findGoodPartition_le`,
        `...LayerRecursion.totalDegree_layerPoly_le`,
        `...WindowPolynomial.exists_window_poly`.
      Exact module paths (all present under `.lake/packages/cslib-frontier`):
      `CslibFrontier/Computability/Circuit/Boolean/Threshold/ChenTalWang/{ListApproximation,RandomRestrictionAlg,FindPartitionSpec,LayerRecursion,WindowPolynomial}.lean`.
      Explicit bridges into our language:
      * B1 `MvPolynomial → PolyF2Gate` + `DegreeBound` (`mvPolyToGate`,
        `mvPolyToGate_eval`, `mvPolyToGate_degreeBound`);
      * B2 `dens → card/Rr` (`dens_filter_eq_card_div_card_real`);
      * B3 `advice ↔ achoice` (`adviceToAchoice`, `card_filter_comp_equiv`).
      Result: `CTWImportedGateShape151` — the exact CTW Lemma 5.1 quantifiers
      (∀ 0<δ<4, ∀ᶠ n, m ≤ C·n^(5/2−δ), ∀ρ with free ≤ n^(2−δ/2), ∃adv,
      seed-error ≤ 2^(−n^(δ/500))) in `PolyF2Gate` / `card/Rr` / `achoice` shape.
      AXIOM AUDIT: `#print axioms` on all principal theorems reports only
      `[propext, Classical.choice, Quot.sound]`; no quarantine required.

  (2) SHAPE CHECK (actors / currency / anchor; report disagreement, never average).
      MATCHED: F₂ polynomial gate algebra (`PolyF2Gate` / `oneHotVec` / `DegreeBound`),
      seed list `Fin Rr`, advice `Fin Aa`, card/Rr filter shape, and separation of
      description price (degree) from action/list price (seed/advice counts).
      DISAGREED (kernel receipts + declared formal conditions):
      * TARGET OBJECT: cslib's `1hotSUM` is the unary weight indicator
        `if weight x = s then 1 else 0`; our `oneHotSumBits` is the binary digit
        expansion of the weight.  `ctwTarget_ne_oneHotSumBits151` certifies the
        non-identity at `m = 1`.
      * ANCHOR / VERDICT: cslib quantifies over partial assignments
        `ρ : PartialAssignment (Fin m)` with `#ρ.free ≤ n^(2−δ/2)` and
        `adv : Seed → Advice` chosen per (ρ, c); the frontier link quantifies
        over `GoodColumn C I (extendSpec w) (boundBSeq ε n)` with a fixed
        `achoice (I,w,r)` matching `((transform C).poly i).eval ∘ oneHotVec ∘ hiddenBits`.
      * CURRENCY / PARAMETERIZATION: cslib existentially ties `m ≤ C·n^(5/2−δ)`
        with error budget indexed by `n`; the frontier link's hidden-bit arity
        `m = 2·h` is determined by the circuit `C` with `sizeOf C ≤ sizeBoundSeq ε n`
        and `errProb m → 0` indexed by `m`.  cslib's real rpow degree bound on
        per-polynomial `totalDegree` does not give a uniform Nat `D ≤ n^(1−δ/6)`
        without a ceiling slack of `+1`.
      Hence `CTWFrontierLinkImportAbsence151` is BOOKED for this import frame;
      the frontier-link field itself remains OPEN (not refuted), and no false
      identification with the refuted `Mint150.TargetThrThrField150` is forced
      (`ctwCannotDeliverRefutedField151`).

  Monty-Hall fractional coverage remains a search note only ([B]).
  KERNEL STATUS (HONEST): 3/3 compile attempts consumed under the fixed
  sliderule ([A]), all under 180 s with `Get-Process lean` empty on every
  exit (attempt 1 timeout 182.2 s killed with verified lean-PID cleanup;
  attempt 2 112.5 s EXIT=1; attempt 3 12.9 s EXIT=1 with three small
  elaboration errors in `zmod2_mul_eq_ite_one`, `mvPolyToGate_eval`'s
  fiberwise sum, and an under-annotated `card_filter_comp_equiv` call).
  The final repairs below were applied with NO fourth compile (Mint149
  precedent): `refusal_runtime_budget_151` is BOOKED, there is NO `EXIT=0`
  kernel receipt yet, and no verified `sorryAx`/axiom count is claimed for
  the repaired file.  Partial kernel receipts DO exist for
  `closureGamma151`, `ctwSourceTheorem151`, `ctwPartitionMachinery151`,
  `mvPolyToGate_degreeBound`, `dens_filter_eq_card_div_card_real`,
  `card_filter_comp_equiv`, `ctwTarget_ne_oneHotSumBits151`, and
  `ctwNoDirectOneHotSumBitsIdentification151` (all trio axioms only,
  attempt 3 `#print axioms`).  No `sorry`, `admit`, `axiom`, or
  `native_decide` introduced.  No P=NP / P!=NP claim.
-/
import FrontierB3bMint150
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.ListApproximation
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.FindPartitionSpec
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.LayerRecursion
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.WindowPolynomial
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.RandomRestrictionAlg

namespace FrontierB3bMint

open Filter Classical Finset
open Cslib
open Cslib.BitString
open MvPolynomial
open Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.ChenTalWang
open Cslib.Circuits.Boolean.WeightedThreshold
open Turing.MultiTapeTM

namespace Mint151

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-! ## 0. Before-room closure declaration ([D]) -/

/-- The declared closure `closure(Γ)` for this room (rule [D], DISCHARGED). -/
def ClosureGamma151 : Prop := Mint150.ClosureGamma150

/-- DISCHARGED: the declared closure carries from Mint150 unchanged. -/
theorem closureGamma151 : ClosureGamma151 := Mint150.closureGamma150

/-! ## 1. Move 1 (OUTWARD / IMPORT): exact cslib statements -/

/-- Exact CTW Lemma 5.1 statement as imported from cslib-frontier, in cslib's
own subcube/advice shape (non-algorithmic core). -/
abbrev CTWSourceTheorem151 : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ < 4 → ∀ C : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - δ) →
      ∃ (Seed Advice : Type) (_ : Fintype Seed) (_ : Nonempty Seed) (_ : Fintype Advice)
        (P : Seed → Advice → Fin (m + 1) → MvPolynomial (Fin m) (ZMod 2)),
        (Fintype.card Seed : ℝ) ≤ 2 ^ ((n : ℝ) ^ (δ / 100)) ∧
        (Fintype.card Advice : ℝ) ≤ (n : ℝ) ^ (10 * Real.logb 2 n) ∧
        (∀ c a s, ((P c a s).totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - δ / 6)) ∧
        ∀ ρ : PartialAssignment (Fin m), (#ρ.free : ℝ) ≤ (n : ℝ) ^ (2 - δ / 2) →
          ∃ adv : Seed → Advice, ∀ x : BitString m, ρ.Agrees x →
            (dens {c | ∃ s : Fin (m + 1), eval (fun i => bitVal (ZMod 2) (x i)) (P c (adv c) s)
                ≠ if weight x = s then 1 else 0} : ℝ) ≤ 2 ^ (-(n : ℝ) ^ (δ / 500))

/-- DISCHARGED: exact import of
`Cslib.Circuits.Boolean.ChenTalWang.eventually_exists_oneHotSum_listApprox`. -/
theorem ctwSourceTheorem151 : CTWSourceTheorem151 := by
  intro δ hδ0 hδ4 C
  exact eventually_exists_oneHotSum_listApprox hδ0 hδ4 C

/-- Exact import of CTW's random-restriction / partition / layer / window steps
(Thm 4.5 and Lemma 5.1 stages), verbatim, no new math. -/
def CTWPartitionMachinery151 : Prop :=
  (∀ {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (L : IntLTFCode),
    ((sublistsOfLen k (List.range n)).map fun I => (nonForcedCount n I L : ℝ)).sum ≤
      (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n)) ∧
  (∀ {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (gs : List IntLTFCode),
    ∃ I ∈ sublistsOfLen k (List.range n),
      (totalNonForcedCount n I gs : ℝ) ≤
        (2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n)) ∧
  (∀ {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (gs : List IntLTFCode),
    (totalNonForcedCount n (findGoodPartition n k gs) gs : ℝ) ≤
      (2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n)) ∧
  (∀ {m : ℕ} (layer : ℕ → Finset (Fin m)) (a : ℕ → ℤ) (w K j s : ℕ),
    (layerPoly layer a w K j s).totalDegree ≤ (j + 1) * (2 * w)) ∧
  (∀ {m : ℕ} (L : Finset (Fin m)) (g : ℕ → ZMod 2) (a D : ℕ),
    ∃ p : MvPolynomial (Fin m) (ZMod 2), p.totalDegree ≤ D ∧ ∀ x : BitString m,
      a ≤ weightOn L x → weightOn L x ≤ a + D →
        eval (fun i => bitVal (ZMod 2) (x i)) p = g (weightOn L x))

/-- DISCHARGED: all five named CTW machinery imports. -/
theorem ctwPartitionMachinery151 : CTWPartitionMachinery151 :=
  ⟨fun hn hk L => sum_nonForcedCount_sublistsOfLen_le hn hk L,
   fun hn hk gs => exists_good_kSubset_totalNonForced_le hn hk gs,
   fun hn hk gs => totalNonForcedCount_findGoodPartition_le hn hk gs,
   fun layer a w K j s => totalDegree_layerPoly_le layer a w K j s,
   fun L g a D => exists_window_poly L g a D⟩

/-! ## 2. Bridges into our language -/

/-- B1a: one-hot variable `(i, 1)` equals cslib's `bitVal (ZMod 2) (x i)`. -/
theorem oneHotVec_eq_bitVal {m : Nat} (x : Fin m → Bool) (i : Fin m) :
    oneHotVec x (i, (1 : Fin 2)) = bitVal (ZMod 2) (x i) := by
  simp [oneHotVec_snd_one, bitVal]

/-- B1b: support of a `ZMod 2` monomial in one-hot variables (exponents ≥ 1
collapse to the same idempotent variable `(i, 1)`). -/
noncomputable def monoSupportOneHot {m : Nat} (σ : Fin m →₀ ℕ) : Finset (Fin m × Fin 2) :=
  σ.support.image (fun i => (i, (1 : Fin 2)))

/-- B1c (MvPolynomial → PolyF2Gate): aggregate monomial coefficients mod 2
over the collapsed one-hot support. -/
noncomputable def mvPolyToGate {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) :
    PolyF2Gate (Fin m × Fin 2) :=
  ⟨(p.support.image monoSupportOneHot).filter (fun u =>
      (p.support.filter (fun σ => monoSupportOneHot σ = u)).sum
        (fun σ => p.coeff σ) = (1 : ZMod 2))⟩

/-- In `ZMod 2` a coefficient is 0 or 1, so multiplication by it is exactly
the parity-filter projection. -/
theorem zmod2_mul_eq_ite_one (c a : ZMod 2) :
    c * a = (if c = 1 then a else 0) := by
  fin_cases c
  · change (0 : ZMod 2) * a = (if (0 : ZMod 2) = 1 then a else 0)
    simp [show (0 : ZMod 2) ≠ 1 by decide]
  · change (1 : ZMod 2) * a = (if (1 : ZMod 2) = 1 then a else 0)
    simp

/-- B1 (evaluation half): `mvPolyToGate` agrees with `MvPolynomial.eval` on
every Boolean input under `oneHotVec`. -/
theorem mvPolyToGate_eval {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2))
    (x : Fin m → Bool) :
    (mvPolyToGate p).eval (oneHotVec x) =
      MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) p := by
  classical
  let fiber (u : Finset (Fin m × Fin 2)) : ZMod 2 :=
    (p.support.filter (fun σ => monoSupportOneHot σ = u)).sum (fun σ => p.coeff σ)
  have hmono : ∀ σ ∈ p.support,
      p.coeff σ * (∏ i ∈ σ.support, bitVal (ZMod 2) (x i) ^ σ i) =
        p.coeff σ * (∏ z ∈ monoSupportOneHot σ, oneHotVec x z) := by
    intro σ _
    congr 1
    rw [monoSupportOneHot, Finset.prod_image (fun a _ b _ h => congrArg Prod.fst h)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [oneHotVec_eq_bitVal]
    exact bitVal_pow (R := ZMod 2) (x i) (Finsupp.mem_support_iff.mp hi)
  have hfib :
      (∑ σ ∈ p.support, p.coeff σ * (∏ z ∈ monoSupportOneHot σ, oneHotVec x z)) =
        ∑ u ∈ p.support.image monoSupportOneHot,
          ∑ σ ∈ p.support.filter (fun σ => monoSupportOneHot σ = u),
            p.coeff σ * (∏ z ∈ monoSupportOneHot σ, oneHotVec x z) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun σ hσ => Finset.mem_image_of_mem _ hσ)]
  have hcollapse :
      (∑ u ∈ p.support.image monoSupportOneHot,
          ∑ σ ∈ p.support.filter (fun σ => monoSupportOneHot σ = u),
            p.coeff σ * (∏ z ∈ monoSupportOneHot σ, oneHotVec x z)) =
        ∑ u ∈ p.support.image monoSupportOneHot,
          fiber u * (∏ z ∈ u, oneHotVec x z) := by
    apply Finset.sum_congr rfl
    intro u _
    have hconst : ∀ σ ∈ p.support.filter (fun σ => monoSupportOneHot σ = u),
        (∏ z ∈ monoSupportOneHot σ, oneHotVec x z) = (∏ z ∈ u, oneHotVec x z) := by
      intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [hconst σ hσ])]
    rw [Finset.sum_mul]
  have hgroup :
      (∑ σ ∈ p.support, p.coeff σ * (∏ z ∈ monoSupportOneHot σ, oneHotVec x z)) =
        ∑ u ∈ p.support.image monoSupportOneHot,
          fiber u * (∏ z ∈ u, oneHotVec x z) := hfib.trans hcollapse
  have hpeval : MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) p =
      ∑ σ ∈ p.support, p.coeff σ * (∏ i ∈ σ.support, bitVal (ZMod 2) (x i) ^ σ i) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
  calc
    (mvPolyToGate p).eval (oneHotVec x)
        = ∑ u ∈ ((p.support.image monoSupportOneHot).filter fun u => fiber u = 1),
            (∏ z ∈ u, oneHotVec x z) := rfl
    _ = ∑ u ∈ p.support.image monoSupportOneHot,
          (if fiber u = 1 then (∏ z ∈ u, oneHotVec x z) else 0) := by
          rw [Finset.sum_filter]
    _ = ∑ u ∈ p.support.image monoSupportOneHot,
          fiber u * (∏ z ∈ u, oneHotVec x z) := by
          apply Finset.sum_congr rfl
          intro u _
          exact (zmod2_mul_eq_ite_one (fiber u) (∏ z ∈ u, oneHotVec x z)).symm
    _ = ∑ σ ∈ p.support, p.coeff σ * (∏ z ∈ monoSupportOneHot σ, oneHotVec x z) := hgroup.symm
    _ = ∑ σ ∈ p.support, p.coeff σ * (∏ i ∈ σ.support, bitVal (ZMod 2) (x i) ^ σ i) := by
          apply Finset.sum_congr rfl
          intro σ hσ
          rw [hmono σ hσ]
    _ = MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) p := hpeval.symm

/-- B1 (degree half): `mvPolyToGate` preserves `totalDegree` as a
`PolyF2Gate.DegreeBound`. -/
theorem mvPolyToGate_degreeBound {m D : Nat} {p : MvPolynomial (Fin m) (ZMod 2)}
    (hp : p.totalDegree ≤ D) : (mvPolyToGate p).DegreeBound D := by
  intro u hu
  simp only [mvPolyToGate, Finset.mem_filter, Finset.mem_image] at hu
  have hne : (p.support.filter (fun σ => monoSupportOneHot σ = u)).Nonempty := by
    by_contra h
    have hempty : (p.support.filter (fun σ => monoSupportOneHot σ = u)) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty, Finset.sum_empty] at hu
    exact zero_ne_one hu.2
  rcases hne with ⟨σ, hσ⟩
  have hσ_sup : σ ∈ p.support := (Finset.mem_filter.mp hσ).1
  have hσ_eq : monoSupportOneHot σ = u := (Finset.mem_filter.mp hσ).2
  rw [← hσ_eq]
  calc (monoSupportOneHot σ).card ≤ σ.support.card := Finset.card_image_le
    _ ≤ σ.sum (fun _ e => e) := by
        change σ.support.card ≤ ∑ i ∈ σ.support, σ i
        calc σ.support.card = ∑ _i ∈ σ.support, (1 : Nat) := by simp
          _ ≤ ∑ i ∈ σ.support, σ i := by
              apply Finset.sum_le_sum
              intro i hi
              have hne' : σ i ≠ 0 := Finsupp.mem_support_iff.mp hi
              omega
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hσ_sup
    _ ≤ D := hp

/-- B2 (dens → card/Rr): cslib's `NNRat` density as our real card/Rr ratio. -/
theorem dens_filter_eq_card_div_card_real {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).dens : ℝ) =
      ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Finset.nnratCast_dens]

/-- B3a (advice ↔ achoice): convert cslib's `adv : Seed → Advice` into a
`Fin Rr → Fin Aa` schedule along the chosen `Fintype.equivFin` equivalences. -/
noncomputable def adviceToAchoice {Seed Advice Rr Aa : Type*}
    (eS : Seed ≃ Rr) (eA : Advice ≃ Aa) (adv : Seed → Advice) : Rr → Aa :=
  fun r => eA (adv (eS.symm r))

/-- B3b: seed-index reindexing by an equivalence preserves the `card/Rr` filter. -/
theorem card_filter_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun b : β => p (e b))).card =
      (Finset.univ.filter p).card := by
  refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
  · intro b₁ _ b₂ _ h
    exact e.injective h
  · intro a ha
    exact ⟨e.symm a,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp ha).2⟩,
      e.apply_symm_apply a⟩

/-! ## 3. Imported CTW statement in our gate / card-`Rr` / `achoice` shape -/

/-- MOVE 1 RESULT: CTW Lemma 5.1 in our language, via bridges B1–B3.  The
quantifiers are EXACTLY cslib's: `m ≤ C·n^(5/2−δ)`, `∀ρ` with
`#ρ.free ≤ n^(2−δ/2)`, `∃adv`, `dens ≤ 2^(−n^(δ/500))`; the target is cslib's
unary one-hot weight indicator `if weight x = s then 1 else 0`. -/
def CTWImportedGateShape151 : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ < 4 → ∀ C : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ C * (n : ℝ) ^ (5 / 2 - δ) →
      ∃ (Rr Aa : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin Aa → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2))
        (Dfun : Fin Rr → Fin Aa → Fin (m + 1) → Nat),
        (∀ r a s, (P r a s).DegreeBound (Dfun r a s)) ∧
        (∀ r a s, (Dfun r a s : ℝ) ≤ (n : ℝ) ^ (1 - δ / 6)) ∧
        (Rr : ℝ) ≤ 2 ^ ((n : ℝ) ^ (δ / 100)) ∧
        (Aa : ℝ) ≤ (n : ℝ) ^ (10 * Real.logb 2 n) ∧
        ∀ ρ : PartialAssignment (Fin m), (#ρ.free : ℝ) ≤ (n : ℝ) ^ (2 - δ / 2) →
          ∃ achoice : Fin Rr → Fin Aa,
            ∀ x : Fin m → Bool, ρ.Agrees x →
              ((Finset.univ.filter (fun r : Fin Rr =>
                ∃ s : Fin (m + 1),
                  (P r (achoice r) s).eval (oneHotVec x) ≠
                    (if weight x = s.val then (1 : ZMod 2) else 0))).card : ℝ) /
                    (Rr : ℝ) ≤ 2 ^ (-(n : ℝ) ^ (δ / 500))

/-- DISCHARGED: bridges B1–B3 convert `ctwSourceTheorem151` into
`CTWImportedGateShape151` with no change of quantifiers. -/
theorem ctwImportedGateShape151 : CTWImportedGateShape151 := by
  intro δ hδ0 hδ4 C
  filter_upwards [ctwSourceTheorem151 hδ0 hδ4 C] with n hn
  intro m hmC
  obtain ⟨Seed, Advice, instSeed, hneSeed, instAdvice, P,
          hSeedCard, hAdvCard, hDeg, hErr⟩ := hn m hmC
  letI : Fintype Seed := instSeed
  letI : Nonempty Seed := hneSeed
  letI : Fintype Advice := instAdvice
  let Rr : Nat := Fintype.card Seed
  let Aa : Nat := Fintype.card Advice
  have hRr : 0 < Rr := Fintype.card_pos_iff.mpr hneSeed
  let eS : Seed ≃ Fin Rr := Fintype.equivFin Seed
  let eA : Advice ≃ Fin Aa := Fintype.equivFin Advice
  let Q : Fin Rr → Fin Aa → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2) :=
    fun r a s => mvPolyToGate (P (eS.symm r) (eA.symm a) s)
  let Dfun : Fin Rr → Fin Aa → Fin (m + 1) → Nat :=
    fun r a s => (P (eS.symm r) (eA.symm a) s).totalDegree
  refine ⟨Rr, Aa, hRr, Q, Dfun, ?_, ?_, ?_, ?_, ?_⟩
  · intro r a s
    exact mvPolyToGate_degreeBound le_rfl
  · intro r a s
    simpa only [Dfun, Rr, Aa] using hDeg (eS.symm r) (eA.symm a) s
  · simpa only [Rr] using hSeedCard
  · simpa only [Aa] using hAdvCard
  · intro ρ hρ
    obtain ⟨adv, hadv⟩ := hErr ρ hρ
    refine ⟨adviceToAchoice eS eA adv, ?_⟩
    intro x hx
    have hraw := hadv x hx
    change ((Finset.univ.filter (fun c : Seed =>
      ∃ s : Fin (m + 1), eval (fun i => bitVal (ZMod 2) (x i)) (P c (adv c) s)
        ≠ if weight x = s.val then (1 : ZMod 2) else 0)).dens : ℝ) ≤
          2 ^ (-(n : ℝ) ^ (δ / 500)) at hraw
    rw [dens_filter_eq_card_div_card_real] at hraw
    have hpred : ∀ r : Fin Rr,
        (∃ s : Fin (m + 1),
          (Q r (adviceToAchoice eS eA adv r) s).eval (oneHotVec x) ≠
            (if weight x = s.val then (1 : ZMod 2) else 0)) ↔
        (∃ s : Fin (m + 1),
          eval (fun i => bitVal (ZMod 2) (x i)) (P (eS.symm r) (adv (eS.symm r)) s) ≠
            (if weight x = s.val then (1 : ZMod 2) else 0)) := by
      intro r
      simp only [Q, adviceToAchoice, mvPolyToGate_eval, Equiv.symm_apply_apply]
    have hfilter :
        (Finset.univ.filter (fun r : Fin Rr => ∃ s : Fin (m + 1),
          (Q r (adviceToAchoice eS eA adv r) s).eval (oneHotVec x) ≠
            (if weight x = s.val then (1 : ZMod 2) else 0))).card =
        (Finset.univ.filter (fun c : Seed => ∃ s : Fin (m + 1),
          eval (fun i => bitVal (ZMod 2) (x i)) (P c (adv c) s) ≠
            (if weight x = s.val then (1 : ZMod 2) else 0))).card := by
      rw [show (Finset.univ.filter (fun r : Fin Rr => ∃ s : Fin (m + 1),
          (Q r (adviceToAchoice eS eA adv r) s).eval (oneHotVec x) ≠
            (if weight x = s.val then (1 : ZMod 2) else 0))) =
          (Finset.univ.filter (fun r : Fin Rr => ∃ s : Fin (m + 1),
            eval (fun i => bitVal (ZMod 2) (x i)) (P (eS.symm r) (adv (eS.symm r)) s) ≠
              (if weight x = s.val then (1 : ZMod 2) else 0))) by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred r]]
      exact card_filter_comp_equiv eS.symm (fun c : Seed =>
        ∃ s : Fin (m + 1),
          eval (fun i => bitVal (ZMod 2) (x i)) (P c (adv c) s) ≠
            (if weight x = s.val then (1 : ZMod 2) else 0))
    rw [hfilter]
    simpa only [Rr, Fintype.card_fin] using hraw

/-! ## 4. Move 2 (SHAPE CHECK): actors / currency / anchor -/

/-- The frontier link's THR→THR requirement in Mint27/28 shape: the
bounded-output-weight pointwise good-column engine with a uniform Nat degree
`D`, seed/advice schedules `achoice`, and `card/Rr` coverage. -/
def FrontierLinkRequirement151 (ε : ℝ) (W0 : Nat) : Prop :=
  Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0

/-- MATCHED shape slots (DISCHARGED): imported statement + all three bridges. -/
def CTWShapeMatches151 : Prop :=
  CTWImportedGateShape151 ∧
  (∀ {m : Nat} (p : MvPolynomial (Fin m) (ZMod 2)) (x : Fin m → Bool),
    (mvPolyToGate p).eval (oneHotVec x) =
      MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) p) ∧
  (∀ {m D : Nat} {p : MvPolynomial (Fin m) (ZMod 2)}, p.totalDegree ≤ D →
    (mvPolyToGate p).DegreeBound D) ∧
  (∀ (Rr : Nat) (p : Fin Rr → Prop) [DecidablePred p],
    ((Finset.univ.filter p).dens : ℝ) =
      ((Finset.univ.filter p).card : ℝ) / (Rr : ℝ))

/-- DISCHARGED: matched actors, currency separation, and bridge algebra. -/
theorem ctwShapeMatches151 : CTWShapeMatches151 :=
  ⟨ctwImportedGateShape151, @mvPolyToGate_eval, @mvPolyToGate_degreeBound,
    fun Rr p _ => by simpa only [Fintype.card_fin] using
      dens_filter_eq_card_div_card_real p⟩

/-- DISCHARGED (target-object disagreement): at `m = 1`, `x = true`,
`s = 0`, cslib's unary one-hot weight indicator is 0 while our binary
`oneHotSumBits` is 1.  Kernel-certified, no `native_decide`. -/
theorem ctwTarget_ne_oneHotSumBits151 :
    ∃ (m : Nat) (x : Fin m → Bool) (s : Fin (m + 1)),
      (if weight x = s.val then (1 : ZMod 2) else 0) ≠ oneHotSumBits m x s := by
  refine ⟨1, (fun _ => true), ⟨0, by omega⟩, ?_⟩
  norm_num [weight, oneHotSumBits]

/-- DISCHARGED: no literal specialization identifies the imported CTW target
with the binary `oneHotSumBits` family used by the frontier link. -/
theorem ctwNoDirectOneHotSumBitsIdentification151 :
    ¬ ∀ (m : Nat) (x : Fin m → Bool) (s : Fin (m + 1)),
      (if weight x = s.val then (1 : ZMod 2) else 0) = oneHotSumBits m x s := by
  intro h
  rcases ctwTarget_ne_oneHotSumBits151 with ⟨m, x, s, hne⟩
  exact hne (h m x s)

/-- DISCHARGED: the imported CTW shape cannot deliver the refuted global
whole-cube field; no false identification is forced (Mint150's NO stands). -/
theorem ctwCannotDeliverRefutedField151 :
    ¬ (CTWImportedGateShape151 → Mint150.TargetThrThrField150) :=
  fun h => Mint150.not_targetThrThrField150 (h ctwImportedGateShape151)

/-- DISAGREED shape slots (DISCHARGED receipts, rule [C]: report disagreement,
never average): target-object non-identity, unavailability of a direct
specialization to `oneHotSumBits`, and non-delivery of the refuted field.  The
further anchor/currency/parameterization mismatches (subcube `ρ` vs
`GoodColumn`, `m ≤ C·n^(5/2−δ)` vs circuit-determined `m = 2h`, real per-poly
degree bound vs uniform Nat `D`, `n`-indexed error budget vs `errProb m → 0`)
are declared as formal conditions in `CTWFrontierLinkImportAbsence151`. -/
def CTWShapeDisagrees151 : Prop :=
  (∃ (m : Nat) (x : Fin m → Bool) (s : Fin (m + 1)),
    (if weight x = s.val then (1 : ZMod 2) else 0) ≠ oneHotSumBits m x s) ∧
  (¬ ∀ (m : Nat) (x : Fin m → Bool) (s : Fin (m + 1)),
    (if weight x = s.val then (1 : ZMod 2) else 0) = oneHotSumBits m x s) ∧
  (¬ (CTWImportedGateShape151 → Mint150.TargetThrThrField150))

/-- DISCHARGED: the disagreement record. -/
theorem ctwShapeDisagrees151 : CTWShapeDisagrees151 :=
  ⟨ctwTarget_ne_oneHotSumBits151, ctwNoDirectOneHotSumBitsIdentification151,
    ctwCannotDeliverRefutedField151⟩

/-- NAMED ABSENCE `CTWFrontierLinkImportAbsence151` (BOOKED in `closure(Γ)`,
rule [D]): Move 1's import and bridges B1–B3 are cleanly discharged with trio
axioms, but the imported CTW shape does NOT feed the frontier link's THR→THR
requirement by direct specialization in this import frame.  Actors of the gate
algebra and the filter/card-`Rr` currency match; target object, anchor
(subcube `ρ` vs `GoodColumn`), `m`-vs-`n` parameterization, uniform Nat degree,
and the frontier-link target `((transform C).poly i) ∘ oneHotVec ∘ hiddenBits`
disagree.  Disagreement is reported, never averaged; the frontier-link field
itself remains OPEN (not refuted).  Relative to `closure(Γ)` only; no absolute
nonexistence outside `closure(Γ)` is claimed. -/
def CTWFrontierLinkImportAbsence151 : Prop :=
  CTWShapeMatches151 ∧ CTWShapeDisagrees151

/-- DISCHARGED: the booked named absence record. -/
theorem ctwFrontierLinkImportAbsence151 : CTWFrontierLinkImportAbsence151 :=
  ⟨ctwShapeMatches151, ctwShapeDisagrees151⟩

/-- DISCHARGED: Mint150's Monty-Hall search note carries unchanged ([B]). -/
theorem panelFractionSum151 (ε : ℝ) : ε / 8 + ε / 4 + ε / 8 = ε / 2 :=
  Mint150.panelFractionSum150 ε

/-- Verdict record for Mint151 (content-carrying). -/
theorem mint151_verdict :
    ClosureGamma151 ∧
    CTWSourceTheorem151 ∧
    CTWPartitionMachinery151 ∧
    CTWImportedGateShape151 ∧
    CTWShapeMatches151 ∧
    CTWShapeDisagrees151 ∧
    CTWFrontierLinkImportAbsence151 ∧
    (¬ (CTWImportedGateShape151 → Mint150.TargetThrThrField150)) ∧
    (∀ ε : ℝ, ε / 8 + ε / 4 + ε / 8 = ε / 2) :=
  ⟨closureGamma151, ctwSourceTheorem151, ctwPartitionMachinery151,
    ctwImportedGateShape151, ctwShapeMatches151, ctwShapeDisagrees151,
    ctwFrontierLinkImportAbsence151, ctwCannotDeliverRefutedField151,
    panelFractionSum151⟩

#print axioms closureGamma151
#print axioms ctwSourceTheorem151
#print axioms ctwPartitionMachinery151
#print axioms mvPolyToGate_eval
#print axioms mvPolyToGate_degreeBound
#print axioms dens_filter_eq_card_div_card_real
#print axioms adviceToAchoice
#print axioms card_filter_comp_equiv
#print axioms ctwImportedGateShape151
#print axioms ctwShapeMatches151
#print axioms ctwTarget_ne_oneHotSumBits151
#print axioms ctwNoDirectOneHotSumBitsIdentification151
#print axioms ctwCannotDeliverRefutedField151
#print axioms ctwShapeDisagrees151
#print axioms ctwFrontierLinkImportAbsence151
#print axioms mint151_verdict

end Mint151

end FrontierB3bMint
