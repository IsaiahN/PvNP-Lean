/-
  ROOM hinge_121 / BATCH 02 -- TWO CODE-LEVEL NON-BLACK-BOX MECHANISMS:
  (M1, repaired) TAUTOLOGICAL-VARIABLE PADDING AND (M2) CANONICAL-PREFIX
  SHANNON DESCENT ON `SharpSAT.verifier`, AGAINST `OrderPredicate110`.

  USER DIRECTION: "work on 1-3"; item 3 = Gap 1 directly, a genuinely NEW
  non-relativizing counting/order technique to inhabit OrderPredicate110 /
  PPSubsetPCeqP48 = thresholdComparisonEQ49.

  SOLE IN-REPO IMPORT: FrontierBoundary117_b02.
  [A] SLIDERULE / HOW TOLERANCE fixed in advance: 3 compile attempts x 180 s
      per batch, 2 batches declared before first compile, serialized slot
      -Owner hinge-121; no re-widening. Batch b01 was refused at 3/3 with
      `refusal_runtime_budget_121_b01` (exact error
      `FrontierHinge121_b01.lean:375:15: invalid 'by' tactic, expected type
      has not been provided`); no 4th compile of b01. M1 is carried here in
      repaired form inside b02's own declared budget.
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation.
  [C] unbundle-vs-import are two independent moves when a compound residue is
      actually two named errors.
  [D] closure declared as a formal condition per room; the universe outside it
      is unclosed, a compound of infinity.

  FIXED TARGET [A] (never widened): OrderPredicate110
  (lean/FrontierThreshold110.lean:70), granularity 1, additive 0, Set.univ,
  fixed polynomial degree k, separate [bits]/[actions] over Theorem 58.2's
  N = 2^n full-read floor.

  ANTI-ALIAS: no def below is an alias of OrderPredicate110, PPSubsetPCeqP48,
  thresholdComparisonEQ49, HalfCertShape k, ExactCertShape k, hAbs or hPP;
  none is used as a hypothesis of a claimed unconditional bridge.
  No unconditional P=NP or P!=NP claim.
-/
import FrontierBoundary117_b02

namespace FrontierHinge121_b02

open FrontierBoundary117_b02
open FrontierThreshold110
open FrontierUnlimited108
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open FrontierNewAtom103
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for hinge_121 b02. -/
def ClosureGamma121B : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma121B`: no hypothesis, no added constant. -/
theorem closureGamma121B : ClosureGamma121B :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section MechanismM1_SyntaxPadding

/-- CODE-LEVEL UNIT OF M1: a tautological binary clause over `v`. -/
def tautClause121 (v : ℕ) : Clause ℕ := [(v, false), (v, true)]

/-- SYNTAX-DRIVEN PADDING STEP: append the tautological clause to the CNF. -/
def padTautAt121 (C : CNF ℕ) (v : ℕ) : CNF ℕ := C ++ [tautClause121 v]

theorem eval_tautClause121 (σ : ℕ → Bool) (v : ℕ) :
    Clause.eval σ (tautClause121 v) = true := by
  cases h : σ v <;> simp [tautClause121, Clause.eval, Literal.eval, h]

theorem eval_padTautAt121 (C : CNF ℕ) (v : ℕ) (σ : ℕ → Bool) :
    (padTautAt121 C v).eval σ = C.eval σ := by
  change (C ++ [tautClause121 v]).all (Clause.eval σ) = C.all (Clause.eval σ)
  simp [eval_tautClause121]

theorem vars_padTautAt121 (C : CNF ℕ) (v : ℕ) :
    (padTautAt121 C v).vars = C.vars ++ [v, v] := by
  simp [padTautAt121, tautClause121, CNF.vars]

/-- NON-RELATIVIZING SUBSTRATE WITNESS (M1): count amplification is triggered
    by a syntactic condition on `CNF.vars.toFinset`, absent for an oracle. -/
theorem padTautAt121_freshness_signal (C : CNF ℕ) (v : ℕ) :
    v ∉ C.vars ↔ (padTautAt121 C v).vars.toFinset.card =
      C.vars.toFinset.card + 1 := by
  have hfin : (padTautAt121 C v).vars.toFinset = insert v C.vars.toFinset := by
    simp [vars_padTautAt121]
  rw [hfin]
  constructor
  · intro hv
    have hv' : v ∉ C.vars.toFinset := by simpa using hv
    simp [hv']
  · intro hcard hv
    have hv' : v ∈ C.vars.toFinset := by simpa using hv
    have hins : insert v C.vars.toFinset = C.vars.toFinset :=
      Finset.insert_eq_of_mem hv'
    rw [hins] at hcard
    omega

theorem mem_lt_sum_add_one {l : List ℕ} {u : ℕ} (hu : u ∈ l) : u < l.sum + 1 := by
  induction l with
  | nil => simp at hu
  | cons a as ih =>
      simp only [List.sum_cons, List.mem_cons] at hu ⊢
      rcases hu with rfl | hu
      · omega
      · have h := ih hu
        omega

def padBase121 (C : CNF ℕ) : ℕ := C.vars.sum + 1

theorem lt_padBase121 {C : CNF ℕ} {u : ℕ} (hu : u ∈ C.vars) :
    u < padBase121 C := by
  simpa only [padBase121] using mem_lt_sum_add_one hu

/-- EXACT COUNT DOUBLING (granularity 1, additive 0) from the CNF syntax. -/
theorem sharpSAT_padTautAt121 (C : CNF ℕ) (v : ℕ) (hv : v ∉ C.vars) :
    SharpSAT (padTautAt121 C v) = 2 * SharpSAT C := by
  classical
  let Q : (C.vars.toFinset → Bool) → Prop :=
    fun τ => C.eval (C.extendAssignment τ) = true
  have hcount : SharpSAT (padTautAt121 C v) =
      (Finset.univ.filter (fun p : (C.vars.toFinset → Bool) × Bool => Q p.1)).card := by
    unfold SharpSAT
    refine CNF.modelCount_eq_card_filter
      (φ := padTautAt121 C v)
      (fun σ : ℕ → Bool => ((fun u : C.vars.toFinset => σ u.1), σ v))
      (fun p : (C.vars.toFinset → Bool) × Bool => Q p.1) ?_ ?_
    · intro σ τ _ _
      constructor
      · intro hp u hu
        have huC : u ∈ C.vars ∨ u = v := by
          rw [vars_padTautAt121] at hu
          rcases List.mem_append.mp hu with h | h
          · exact Or.inl h
          · have : u = v := by simpa using h
            exact Or.inr this
        rcases huC with huC | rfl
        · have hfst : (fun x : C.vars.toFinset => σ x.1) =
              (fun x : C.vars.toFinset => τ x.1) := congrArg Prod.fst hp
          exact congrFun hfst ⟨u, List.mem_toFinset.mpr huC⟩
        · exact congrArg Prod.snd hp
      · intro hagree
        apply Prod.ext
        · funext x
          exact hagree x.1 (by rw [vars_padTautAt121]; simp [List.mem_toFinset.mp x.2])
        · exact hagree v (by rw [vars_padTautAt121]; simp)
    · intro p
      constructor
      · intro hp
        let σ : ℕ → Bool :=
          fun u => if h : u ∈ C.vars.toFinset then p.1 ⟨u, h⟩ else p.2
        refine ⟨σ, ?_, ?_⟩
        · rw [eval_padTautAt121]
          refine (CNF.eval_congr (φ := C) (σ := σ)
            (τ := C.extendAssignment p.1) ?_).trans hp
          intro u hu
          have huF : u ∈ C.vars.toFinset := List.mem_toFinset.mpr hu
          dsimp [σ]
          rw [dite_eq_left huF]
          simp [CNF.extendAssignment, huF]
        · apply Prod.ext
          · funext x
            have hx : (x.1 : ℕ) ∈ C.vars.toFinset := x.2
            dsimp [σ]
            simp [hx]
          · have hvF : v ∉ C.vars.toFinset := by simpa using hv
            dsimp [σ]
            rw [dite_eq_right hvF]
      · rintro ⟨σ, hσ, hp⟩
        have hC : C.eval σ = true := by
          rw [← eval_padTautAt121 C v σ]
          exact hσ
        have hp1 : p.1 = fun x : C.vars.toFinset => σ x.1 := by
          have := congrArg Prod.fst hp
          exact this.symm
        dsimp only [Q]
        rw [hp1]
        refine (CNF.eval_congr (φ := C)
          (σ := fun u => if h : u ∈ C.vars.toFinset then σ u else false)
          (τ := σ) ?_).trans hC
        intro u hu
        simp [List.mem_toFinset.mpr hu]
  have hfilter :
      (Finset.univ.filter (fun p : (C.vars.toFinset → Bool) × Bool => Q p.1)).card =
        (Finset.univ.filter Q).card * 2 := by
    have hset : (Finset.univ.filter (fun p : (C.vars.toFinset → Bool) × Bool => Q p.1)) =
        (Finset.univ.filter Q) ×ˢ (Finset.univ : Finset Bool) := by
      ext p
      simp [Finset.mem_product]
    rw [hset, Finset.card_product]
    simp
  have hQ : (Finset.univ.filter Q).card = SharpSAT C := by
    simp only [Q, SharpSAT, CNF.modelCount]
  rw [hcount, hfilter, hQ]
  omega

def padTautIter121 (C : CNF ℕ) (m : ℕ) : CNF ℕ :=
  (List.range m).foldl (fun D i => padTautAt121 D (padBase121 C + i)) C

theorem padTautIter121_succ (C : CNF ℕ) (m : ℕ) :
    padTautIter121 C (m + 1) =
      padTautAt121 (padTautIter121 C m) (padBase121 C + m) := by
  unfold padTautIter121
  rw [List.range_succ, List.foldl_append]
  rfl

theorem vars_padTautIter121_subset (C : CNF ℕ) (m : ℕ) :
    ∀ u ∈ (padTautIter121 C m).vars,
      u ∈ C.vars ∨ ∃ i < m, u = padBase121 C + i := by
  induction m with
  | zero =>
      intro u hu
      left
      simpa [padTautIter121] using hu
  | succ m ih =>
      intro u hu
      rw [padTautIter121_succ] at hu
      rw [vars_padTautAt121] at hu
      rcases List.mem_append.mp hu with hu' | hu'
      · rcases ih u hu' with huC | ⟨i, hi, hEq⟩
        · exact Or.inl huC
        · exact Or.inr ⟨i, by omega, hEq⟩
      · have : u = padBase121 C + m := by simpa using hu'
        exact Or.inr ⟨m, by omega, this⟩

theorem padTautIter121_fresh (C : CNF ℕ) (m : ℕ) :
    padBase121 C + m ∉ (padTautIter121 C m).vars := by
  intro hu
  rcases vars_padTautIter121_subset C m (padBase121 C + m) hu with huC | ⟨i, hi, hEq⟩
  · have hlt := lt_padBase121 huC
    omega
  · omega

theorem sharpSAT_padTautIter121 (C : CNF ℕ) (m : ℕ) :
    SharpSAT (padTautIter121 C m) = 2 ^ m * SharpSAT C := by
  induction m with
  | zero => simp [padTautIter121]
  | succ m ih =>
      rw [padTautIter121_succ,
        sharpSAT_padTautAt121 _ _ (padTautIter121_fresh C m), ih, pow_succ]
      ring

/-- RESTRICTED POSITIVE ORDER RESULT (NOT `Set.univ`, NOT a landmark): the
    padding length is in unary, matching syntax length; granularity 1, additive 0. -/
def paddedFiberOrder121 (t K q : ℕ) : Bool := decide (q ≤ 2 ^ t * K)

theorem paddedFiberOrder121_polyTime :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decide (p.2 ≤ 2 ^ p.1.2 * p.1.1))
      (encProd (encProd encNat encUnary) encNat) encBool := by
  let E := encProd (encProd encNat encUnary) encNat
  have hfst : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1)
      E (encProd encNat encUnary) :=
    ComputableInPolyTime.fst (encProd encNat encUnary) encNat
  have hTidx : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) E encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp hfst
  have hK : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) E encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp hfst
  have hQ : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) E encNat :=
    ComputableInPolyTime.snd (encProd encNat encUnary) encNat
  have hT : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => 2 ^ p.1.2) E encNat :=
    ComputableInPolyTime.binary_two_pow.comp hTidx
  exact binary_le.comp (hQ.prod (ComputableInPolyTime.binary_mul' hT hK))

theorem paddedFiberOrder121_deg :
    ∃ k : ℕ, ComputableInPolyDeg k
      (fun p : (ℕ × ℕ) × ℕ => decide (p.2 ≤ 2 ^ p.1.2 * p.1.1))
      (encProd (encProd encNat encUnary) encNat) encBool :=
  (computableInPolyTime_iff_exists_polyDeg).1 paddedFiberOrder121_polyTime

theorem paddedFiberOrder121_correct
    (r : ℕ → CNF ℕ) (hr : ∀ K : ℕ, SharpSAT (r K) = K) (t K q : ℕ) :
    paddedFiberOrder121 t K q = true ↔
      q ≤ SharpSAT (padTautIter121 (r K) t) := by
  rw [sharpSAT_padTautIter121, hr K]
  simp [paddedFiberOrder121]

theorem padding_ladder_equality_cancels121 (t s s' : ℕ) :
    2 ^ t * s = 2 ^ t * s' ↔ s = s' := by
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) h
  · intro h
    rw [h]

theorem padding_ladder_order_cancels121 (t K q : ℕ) :
    2 ^ t * q ≤ 2 ^ t * K ↔ q ≤ K := by
  constructor
  · intro h
    exact Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos t)
  · intro h
    exact Nat.mul_le_mul_left (2 ^ t) h

theorem padded_equality_iff_of_dvd121 {p : ℕ × ℕ}
    (hdiv : 2 ^ p.1 ∣ p.2) (s : ℕ) :
    2 ^ p.1 * s = p.2 ↔ s = p.2 / 2 ^ p.1 := by
  constructor
  · intro h
    rw [← h]
    exact (Nat.mul_div_right s (Nat.two_pow_pos p.1)).symm
  · intro h
    rw [h]
    exact Nat.mul_div_cancel' hdiv

def paddedTargets121 (Q : List (ℕ × ℕ)) : List ℕ :=
  Q.filterMap (fun p => if 2 ^ p.1 ∣ p.2 then some (p.2 / 2 ^ p.1) else none)

theorem paddedTargets121_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    paddedTargets121 (p :: ps) =
      (if 2 ^ p.1 ∣ p.2 then [p.2 / 2 ^ p.1] else []) ++ paddedTargets121 ps := by
  unfold paddedTargets121
  by_cases h : 2 ^ p.1 ∣ p.2 <;> simp [h]

theorem length_paddedTargets121_le (Q : List (ℕ × ℕ)) :
    (paddedTargets121 Q).length ≤ Q.length := by
  induction Q with
  | nil => simp [paddedTargets121]
  | cons p ps ih =>
      rw [paddedTargets121_cons]
      by_cases h : 2 ^ p.1 ∣ p.2
      · simp [h]
        have := ih
        omega
      · simp [h]
        exact ih.trans (Nat.le_succ _)

/-- EXACT KERNEL-CHECKED FAILING TERM OF M1: padding-ladder equality queries
    reduce to ordinary equality queries and cannot halve the count range. -/
theorem padding_ladder_no_halving121 {lo j : ℕ} (hj : 2 ≤ j)
    (Q : List (ℕ × ℕ)) (hcard : Q.length + 2 ≤ 2 ^ (j - 1))
    (D : ℕ → Bool)
    (hD : ∀ s t : ℕ,
      (∀ p ∈ Q, (2 ^ p.1 * s = p.2 ↔ 2 ^ p.1 * t = p.2)) → D s = D t) :
    ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (D x = true ↔ lo + 2 ^ (j - 1) ≤ x)) := by
  intro hdec
  have hcard' : (paddedTargets121 Q).length + 2 ≤ 2 ^ (j - 1) := by
    have := length_paddedTargets121_le Q
    omega
  have hD' : ∀ s t : ℕ,
      (∀ K ∈ paddedTargets121 Q, (s = K ↔ t = K)) → D s = D t := by
    intro s t hst
    apply hD s t
    intro p hp
    by_cases hdiv : 2 ^ p.1 ∣ p.2
    · have hmem : p.2 / 2 ^ p.1 ∈ paddedTargets121 Q := by
        unfold paddedTargets121
        exact List.mem_filterMap.mpr ⟨p, hp, by simp [hdiv]⟩
      have hstK := hst (p.2 / 2 ^ p.1) hmem
      rw [padded_equality_iff_of_dvd121 hdiv s,
        padded_equality_iff_of_dvd121 hdiv t]
      exact hstK
    · have hs : 2 ^ p.1 * s ≠ p.2 := by
        intro h
        exact hdiv ⟨s, h.symm⟩
      have ht : 2 ^ p.1 * t ≠ p.2 := by
        intro h
        exact hdiv ⟨t, h.symm⟩
      simp [hs, ht]
  exact eqOnly_adversary_no_halving hj (paddedTargets121 Q) hcard' D hD' hdec

theorem padding_ladder_full_read_floor121 (w : ℕ) :
    ∃ (C : CNF ℕ) (m : ℕ),
      w < SharpSAT (padTautIter121 C m) ∧
      Fintype.card (Fin (padBase121 C + m) → Bool) =
        2 ^ (padBase121 C + m) := by
  obtain ⟨r, _hr, hrcnt⟩ := FrontierTierC49.exists_cnfOfCount49
  refine ⟨r (w + 1), 0, ?_, by simp⟩
  simp [padTautIter121, hrcnt (w + 1)]

end MechanismM1_SyntaxPadding

section MechanismM2_CanonicalShannonDescent

/-- CODE-LEVEL VERIFIER SUFFIX BRANCH: fix the first canonical certificate bit
    to `b` and let `SharpSAT.verifier` read the remaining `n` bits. The branch
    skeleton is determined by `SharpSAT.isFirst` on `C.vars`, i.e. by the
    syntax of `C`, not by any oracle interface. -/
def suffixVerifier121 (b : Bool) : (CNF ℕ × List Bool) → Bool :=
  fun x => SharpSAT.verifier (x.1, b :: x.2)

def suffixCount121 (C : CNF ℕ) (b : Bool) (n : ℕ) : ℕ :=
  acceptCount (suffixVerifier121 b) C n

theorem ofFn_fin_one_append121 (b : Bool) (x : List Bool) :
    List.ofFn (fun _ : Fin 1 => b) ++ x = b :: x := by
  simp

/-- EXACT CANONICAL-PREFIX SHANNON SPLIT: the count of canonical certificates
    of length `n + 1` equals the sum of the two code-level suffix branches.
    Granularity 1, additive 0, no approximation or randomness. -/
theorem canonical_shannon_split121 (C : CNF ℕ) (n : ℕ) :
    acceptCount SharpSAT.verifier C (n + 1) =
      suffixCount121 C false n + suffixCount121 C true n := by
  rw [show n + 1 = 1 + n by omega]
  rw [acceptCount_add SharpSAT.verifier C 1 n]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
    (fun u : Fin 1 → Bool =>
      acceptCount (fun x => SharpSAT.verifier (x.1, List.ofFn u ++ x.2)) C n)
    (fun b : Bool =>
      acceptCount (fun x =>
        SharpSAT.verifier (x.1, List.ofFn (fun _ : Fin 1 => b) ++ x.2)) C n)
    (fun _ => rfl)]
  rw [Fintype.sum_bool]
  have hf : ∀ b : Bool,
      (fun x : CNF ℕ × List Bool =>
        SharpSAT.verifier (x.1, List.ofFn (fun _ : Fin 1 => b) ++ x.2)) =
        suffixVerifier121 b := by
    intro b
    funext x
    simp [suffixVerifier121]
  rw [hf false, hf true]
  rw [Nat.add_comm]
  rfl

/-- NON-RELATIVIZING SUBSTRATE WITNESS (M2): when `SharpSAT.isFirst C 0 =
    false`, the canonical verifier forces the first certificate bit to
    `false`, so the `true` suffix branch has count 0. This pruning depends on
    `isFirst` reading the first-occurrence order of `C.vars` in the actual CNF
    syntax; an arbitrary oracle has no such first-occurrence structure. -/
theorem canonical_nonFirst_zero_branch121 (C : CNF ℕ) (n : ℕ)
    (hfirst : SharpSAT.isFirst C 0 = false) :
    suffixCount121 C true n = 0 := by
  unfold suffixCount121 acceptCount
  apply Finset.card_eq_zero.mpr
  rw [Finset.filter_eq_empty_iff]
  intro w _
  have hnot : suffixVerifier121 true (C, List.ofFn w) ≠ true := by
    intro hver
    have hver' : SharpSAT.verifier (C, true :: List.ofFn w) = true := by
      simpa only [suffixVerifier121, ofFn_fin_one_append121] using hver
    simp only [SharpSAT.verifier, Bool.and_eq_true] at hver'
    have hcan := (SharpSAT.canonical_eq_true_iff.mp hver'.2) 0 (by simp)
    have ht : (true :: List.ofFn w).getD 0 false = true := by simp
    have h1 : SharpSAT.isFirst C 0 = true := hcan ht
    rw [hfirst] at h1
    cases h1
  exact hnot

/-- THE EXACT COUNT-DRIVEN FAILING TERM OF M2: the order predicate on the
    whole canonical trie is equivalent to a disjunction whose second branch
    carries `q - suffixCount121 C false n`. The deterministic descent therefore
    requires the EXACT sub-count of the false branch; an equality-only or
    approximation-based choice of half cannot be formed. -/
theorem canonical_shannon_needs_count121 (C : CNF ℕ) (n q : ℕ)
    (hlen : (encCNF C).length = n + 1) :
    q ≤ SharpSAT C ↔
      q ≤ suffixCount121 C false n ∨
      q - suffixCount121 C false n ≤ suffixCount121 C true n := by
  rw [← SharpSAT.acceptCount_verifier C, hlen]
  rw [canonical_shannon_split121 C n]
  constructor
  · intro h
    by_cases hqa : q ≤ suffixCount121 C false n
    · exact Or.inl hqa
    · exact Or.inr (by omega)
  · intro h
    rcases h with hqa | hrest <;> omega

/-- RESTRICTED POSITIVE ORDER RESULT (NOT `Set.univ`, NOT a landmark): when
    the canonical verifier prunes the `true` branch at bit 0 (non-first
    variable position), the whole count sits in the `false` branch, so the
    order predicate reduces to a single suffix subproblem with count
    conservation. -/
theorem canonical_nonFirst_conserves_count121 (C : CNF ℕ) (n : ℕ)
    (hfirst : SharpSAT.isFirst C 0 = false)
    (hlen : (encCNF C).length = n + 1) :
    suffixCount121 C false n = SharpSAT C := by
  rw [← SharpSAT.acceptCount_verifier C, hlen,
    canonical_shannon_split121 C n,
    canonical_nonFirst_zero_branch121 C n hfirst]
  omega

/-- THEOREM 58.2 `N = 2^n` FULL-READ FLOOR for the canonical trie: the number
    of leaves is `2^|encCNF C|`, and `SharpSAT C` accepting leaves is
    unbounded by `exists_cnfOfCount49`. -/
theorem canonical_shannon_full_read_floor121 (w : ℕ) :
    ∃ (C : CNF ℕ),
      w < SharpSAT C ∧
      (Finset.univ.filter (fun x : Fin (encCNF C).length → Bool =>
        SharpSAT.verifier (C, List.ofFn x) = true)).card = SharpSAT C ∧
      Fintype.card (Fin (encCNF C).length → Bool) =
        2 ^ (encCNF C).length := by
  obtain ⟨r, _hr, hrcnt⟩ := FrontierTierC49.exists_cnfOfCount49
  let C := r (w + 1)
  refine ⟨C, ?_, ?_, by simp⟩
  · simp [C, hrcnt (w + 1)]
  · simpa [acceptCount] using (SharpSAT.acceptCount_verifier C)

/-- CONVERGENCE OF BOTH MECHANISMS on the same kernel-checked barrier: even
    granting code-level syntax leverage, equality-only information at the
    padding ladder / prefix nodes cannot halve the count range. -/
theorem canonical_shannon_equality_failing_term121 {lo j : ℕ} (hj : 2 ≤ j)
    (Q : List (ℕ × ℕ)) (hcard : Q.length + 2 ≤ 2 ^ (j - 1))
    (D : ℕ → Bool)
    (hD : ∀ s t : ℕ,
      (∀ p ∈ Q, (2 ^ p.1 * s = p.2 ↔ 2 ^ p.1 * t = p.2)) → D s = D t) :
    ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (D x = true ↔ lo + 2 ^ (j - 1) ≤ x)) :=
  padding_ladder_no_halving121 hj Q hcard D hD

/-- EXPLICIT NON-BRIDGE LEDGER (b02): both mechanisms are kernel-checked with
    trio-only axioms; `OrderPredicate110`, `PPSubsetPCeqP48`,
    `thresholdComparisonEQ49`, `HalfCertShape k`, `hAbs` and `hPP` are NEVER
    inhabited and NEVER used as hypotheses. -/
theorem hinge121_nonbridge_ledger (w : ℕ) :
    (∃ (C : CNF ℕ) (m : ℕ),
      w < SharpSAT (padTautIter121 C m) ∧
      Fintype.card (Fin (padBase121 C + m) → Bool) =
        2 ^ (padBase121 C + m)) ∧
    (∃ (C : CNF ℕ),
      w < SharpSAT C ∧
      (Finset.univ.filter (fun x : Fin (encCNF C).length → Bool =>
        SharpSAT.verifier (C, List.ofFn x) = true)).card = SharpSAT C ∧
      Fintype.card (Fin (encCNF C).length → Bool) =
        2 ^ (encCNF C).length) :=
  ⟨padding_ladder_full_read_floor121 w, canonical_shannon_full_read_floor121 w⟩

end MechanismM2_CanonicalShannonDescent

section Calibration

#print axioms closureGamma121B
#print axioms tautClause121
#print axioms padTautAt121
#print axioms eval_tautClause121
#print axioms eval_padTautAt121
#print axioms vars_padTautAt121
#print axioms padTautAt121_freshness_signal
#print axioms mem_lt_sum_add_one
#print axioms padBase121
#print axioms lt_padBase121
#print axioms sharpSAT_padTautAt121
#print axioms padTautIter121
#print axioms padTautIter121_succ
#print axioms vars_padTautIter121_subset
#print axioms padTautIter121_fresh
#print axioms sharpSAT_padTautIter121
#print axioms paddedFiberOrder121
#print axioms paddedFiberOrder121_polyTime
#print axioms paddedFiberOrder121_deg
#print axioms paddedFiberOrder121_correct
#print axioms padding_ladder_equality_cancels121
#print axioms padding_ladder_order_cancels121
#print axioms padded_equality_iff_of_dvd121
#print axioms paddedTargets121
#print axioms paddedTargets121_cons
#print axioms length_paddedTargets121_le
#print axioms padding_ladder_no_halving121
#print axioms padding_ladder_full_read_floor121
#print axioms suffixVerifier121
#print axioms suffixCount121
#print axioms ofFn_fin_one_append121
#print axioms canonical_shannon_split121
#print axioms canonical_nonFirst_zero_branch121
#print axioms canonical_shannon_needs_count121
#print axioms canonical_nonFirst_conserves_count121
#print axioms canonical_shannon_full_read_floor121
#print axioms canonical_shannon_equality_failing_term121
#print axioms hinge121_nonbridge_ledger

end Calibration

end FrontierHinge121_b02
