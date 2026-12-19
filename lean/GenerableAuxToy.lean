import Mathlib.Tactic
import CslibFrontier.Crypto.Computational.ZeroKnowledge

/-!
# GenerableAuxToy — ROOM GM-1 Generable=>Aux at upstream grade

ONE SCOPED CLAIM (registration, ROOM GM-1): decide, over the ACTUAL upstream
definitions (`Cslib.Crypto.GenerableZeroKnowledge`, ZeroKnowledge.lean:171;
`Cslib.Crypto.AuxiliaryInputZeroKnowledge`, :229), whether
`GenerableZeroKnowledge` implies `AuxiliaryInputZeroKnowledge` for the same
`enc`/`prover`/`isWitness`. Outcomes named before the search: (a) implication
proved upstream; (b) counterexample proved upstream; (c) not built, priced
obstruction. Upstream bodies are read in place under
`PvNP-Lean/lean/.lake/packages/cslib-frontier/`; nothing is vendored. Only the
`ZeroKnowledge` module is imported (no `Amplification` import: the uniform
builder is GK-2's direction and is not used here).

FENCES, mandatory in every stamp: generable != aux != full ZK. The premise
split (uniform `OneWay` buys generable only, GK-2's direction) is not this
room's claim. The full bridge is excluded. The GJ-2 facsimile
`gen_not_aux` (Run 1756) is a different grade and is never upgraded here.

## WHAT IS BUILT (exactly the theorems below)

- `aux_imp_gen_upstream`: the banked upstream direction Aux => Generable,
  applied over the actual definitions (control; ZeroKnowledge.lean:252).
- `gen_aux_on_generable`: the RESTRICTED subcase that closes — Generable
  implies the Aux-shaped conclusion (same simulator, independent
  distinguisher advice `z'`) when all four families `a, w, z, z'` are
  deterministic-polytime-generable. Full Aux quantifies over arbitrary
  polynomially-bounded families; that wider quantifier is NOT closed here.
- `leak_not_generable`: the naive leaky-prover counterexample candidate
  (`encU`, witness-leaking `proverU`, `isWitnessU` constantly true) is proved
  NOT `GenerableZeroKnowledge` over the actual definitions, via the two
  constant generable families `w = [true]` / `w = [false]`.
- `falseWitness_gen_aux`: the vacuous degenerate system (no valid witness
  ever) satisfies both predicates; it separates nothing.
- `generableAuxReceipt`: capstone conjunction of the above, stamped per
  conjunct, no grade merge.

## NAMED GAPS (never claimed)

- The full implication Generable => Aux over arbitrary polynomially-bounded
  families is neither proved nor refuted in this file. The proof attempt
  breaks where non-generable families enter (see the room paper, probe log):
  `GenerableZeroKnowledge.advantage_negligible` needs
  `ComputableInPolyTime a/w/z`, and the distinguisher-preprocessing step needs
  `ComputableInPolyTime z'`; `PolynomiallyBounded` supplies neither.
- No checked counterexample (Generable and not Aux) over the actual
  definitions is exhibited; the leaky candidate above fails Generable itself.
- No scalarization occurs: no bits/actions price is summed.
- No P=NP / P!=NP claim. Route ceiling intact. The kernel is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false

open Cslib.Crypto Cslib.Complexity Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace GenerableAuxToy

/-! ### 1. The degenerate systems (explicit, over actual upstream types) -/

/-- The trivial embedding `Unit ↪ List Bool`, `() ↦ []`. -/
def encU : Unit ↪ List Bool where
  toFun := fun _ => []
  inj' := by intro a b _; exact Unit.ext a b

/-- The witness-leaking prover: answers every query with the witness `w`
itself (`Prover.const w`). -/
noncomputable def proverU : ℕ → Unit → List Bool → Prover Unit :=
  fun _ _ w => Prover.const w

/-- Every witness is valid. -/
def isWitnessU : Unit → List Bool → Bool := fun _ _ => true

/-- No witness is ever valid (the vacuous system). -/
def falseWitnessU : Unit → List Bool → Bool := fun _ _ => false

/-- The one-query malicious verifier: query the prover once, output the
first bit of the reply as a one-bit word (`List.take 1`). -/
def VstarU : ℕ → Unit → List Bool → Cslib.Probability.WordOracleComp Unit (List Bool) :=
  fun _ _ _ => List.take 1 <$> Cslib.ProbOracleComp.query ((), [])

theorem isOraclePPTOn_VstarU : Cslib.Probability.IsOraclePPTOn (encInstanceAuxInput encU) encBits
    (fun p : ℕ × Unit × List Bool => VstarU p.1 p.2.1 p.2.2) := by
  unfold VstarU
  exact Cslib.Probability.IsOraclePPTOn.query_take (input := encInstanceAuxInput encU)
    (request := fun _ => ([] : List Bool)) (limit := fun _ => 1) ()
    (ComputableInPolyTime.const []) (ComputableInPolyTime.const 1)

/-- The real view of the leaky prover against `VstarU` is the pure word
`List.take 1 w`. -/
theorem zkRealView_leak (n : ℕ) (z w : List Bool) :
    zkRealView (proverU n () w) (VstarU n () z) = PMF.pure (List.take 1 w) := by
  simp [zkRealView, VstarU, proverU, Prover.run_map, Prover.run_query, Prover.const, StateT.run]

/-- The test distinguisher: accept exactly the word `[true]`. -/
def advTrue : ℕ → List Bool → Cslib.ProbComp Bool :=
  fun _ view => pure (decide (view = [true]))

theorem isPPT_advTrue : Cslib.Probability.IsPPT encBool advTrue := by
  show Cslib.Probability.IsPPTOn (encPair encUnary encBits) encBool
    (fun p : ℕ × List Bool => (pure (decide (p.2 = [true])) : Cslib.ProbComp Bool))
  fun_prop

theorem succProb_true (n : ℕ) :
    (distinguishingGame (PMF.pure [true]) (advTrue n)).succProbability = 1 := by
  simp [distinguishingGame, Game.withSetup, Game.succProbability, advTrue]

theorem succProb_false (n : ℕ) :
    (distinguishingGame (PMF.pure [false]) (advTrue n)).succProbability = 0 := by
  simp [distinguishingGame, Game.withSetup, Game.succProbability, advTrue]

/-! ### 2. The banked direction and the restricted subcase (upstream grade) -/

/-- **AUX => GENERABLE (upstream control):** applies
`Cslib.Crypto.AuxiliaryInputZeroKnowledge.generableZeroKnowledge`
(ZeroKnowledge.lean:252-255). GENERABLE stamp; direction only. -/
theorem aux_imp_gen_upstream {α : Type} {enc : α ↪ List Bool}
    {prover : ℕ → α → List Bool → Prover Unit}
    {isWitness : α → List Bool → Bool}
    (h : AuxiliaryInputZeroKnowledge enc prover isWitness) :
    GenerableZeroKnowledge enc prover isWitness :=
  AuxiliaryInputZeroKnowledge.generableZeroKnowledge h

/-- **GENERABLE => AUX ON GENERABLE FAMILIES (restricted subcase, upstream
grade):** under `GenerableZeroKnowledge`, for every PPT malicious verifier
there is a PPT witness-free simulator such that for all
deterministic-polytime-generable families `a, w, z, z'` (independent
distinguisher advice `z'` allowed) with valid witnesses, every full-input PPT
distinguisher has negligible advantage. This is Aux's conclusion restricted
to generable families: the full Aux quantifier ranges over arbitrary
polynomially-bounded families and is NOT asserted here (generable != aux).
Proof: upstream `GenerableZeroKnowledge.advantage_negligible`
(ZeroKnowledge.lean:267-288) gives the simulator for advice `z`; the
independent advice `z'` is absorbed by preprocessing the distinguisher
with the generable family `z'`, exactly where a merely polynomially-bounded
`z'` would break the proof (see the room paper's probe log). -/
theorem gen_aux_on_generable {α : Type} {enc : α ↪ List Bool}
    {prover : ℕ → α → List Bool → Prover Unit}
    {isWitness : α → List Bool → Bool}
    (h : GenerableZeroKnowledge enc prover isWitness) :
    ∀ Vstar : ℕ → α → List Bool → Cslib.Probability.WordOracleComp Unit (List Bool),
      Cslib.Probability.IsOraclePPTOn (encInstanceAuxInput enc) encBits
        (fun ⟨n, a, z⟩ => Vstar n a z) →
      ∃ S : ℕ → α → List Bool → Cslib.ProbComp (List Bool),
        Cslib.Probability.IsPPTOn (encInstanceAuxInput enc) encBits
          (fun ⟨n, a, z⟩ => S n a z) ∧
        ∀ (a : ℕ → α) (w z z' : ℕ → List Bool),
          ComputableInPolyTime a encUnary enc →
          ComputableInPolyTime w encUnary encBits →
          ComputableInPolyTime z encUnary encBits →
          ComputableInPolyTime z' encUnary encBits →
          (∀ n, isWitness (a n) (w n) = true) →
          ∀ adversary : ZKDistinguisher α, adversary.IsPPT enc →
            Negligible (fun n => Game.advantage
              (distinguishingGame (zkRealView (prover n (a n) (w n)) (Vstar n (a n) (z n)))
                (adversary n (a n) (z' n)))
              (distinguishingGame (S n (a n) (z n)).eval
                (adversary n (a n) (z' n)))) := by
  intro Vstar hV
  obtain ⟨S, hS, hSzk⟩ := h.advantage_negligible hV
  refine ⟨S, hS, ?_⟩
  intro a w z z' ha hw hz hz' hw_sat adversary hadv
  exact hSzk a w z ha hw hz hw_sat (fun n a _z view => adversary n a (z' n) view)
    (hadv.preprocess (prepare :=
      fun p : (ℕ × α × List Bool) × List Bool => ((p.1.1, p.1.2.1, z' p.1.1), p.2)) (by fun_prop))

/-! ### 3. The degenerate systems decided (upstream grade) -/

/-- **THE VACUOUS SYSTEM SATISFIES BOTH PREDICATES:** with `falseWitnessU` no
family is valid, so both `GenerableZeroKnowledge` and
`AuxiliaryInputZeroKnowledge` hold for `encU`/`proverU` (simulator: the
constant pure `[]`, PPT by `fun_prop`). Generable = Aux here, vacuously;
this system separates nothing. -/
theorem falseWitness_gen_aux :
    GenerableZeroKnowledge encU proverU falseWitnessU ∧
    AuxiliaryInputZeroKnowledge encU proverU falseWitnessU := by
  constructor
  · intro V _hV
    refine ⟨fun _ _ _ => pure [], ?_, ?_⟩
    · show Cslib.Probability.IsPPTOn (encInstanceAuxInput encU) encBits
        (fun _ : ℕ × Unit × List Bool => (pure ([] : List Bool) : Cslib.ProbComp (List Bool)))
      fun_prop
    · intro a w z _ _ _ hw
      have h0 := hw 0
      simp [falseWitnessU] at h0
  · intro V _hV
    refine ⟨fun _ _ _ => pure [], ?_, ?_⟩
    · show Cslib.Probability.IsPPTOn (encInstanceAuxInput encU) encBits
        (fun _ : ℕ × Unit × List Bool => (pure ([] : List Bool) : Cslib.ProbComp (List Bool)))
      fun_prop
    · intro a w z z' _ _ _ _ hw
      have h0 := hw 0
      simp [falseWitnessU] at h0

/-- **THE LEAKY PROVER IS NOT GENERABLE (upstream grade):** `proverU` leaks
the witness to `VstarU`, whose real view is `pure (List.take 1 w)`. The two
constant generable families `w = [true]` and `w = [false]` (same constant
instance and auxiliary input) force any simulator's `[true]`-probability to
tend to both `1` and `0` (test distinguisher `advTrue`, negligible advantage
in both cases), a contradiction. So the naive leaky counterexample candidate
fails at the Generable stage itself; it is not a Generable-and-not-Aux
witness. Proof: from negligibility at decay index `0`, both advantages tend
to `0`, hence are eventually `< 1/2`, i.e. `dist 1 p < 1/2` and
`dist 0 p < 1/2` for the simulator's success probability `p`. -/
theorem leak_not_generable : ¬ GenerableZeroKnowledge encU proverU isWitnessU := by
  intro hGen
  obtain ⟨S, _hS, hSzk⟩ := hGen VstarU isOraclePPTOn_VstarU
  have h1 := hSzk (fun _ => ()) (fun _ => [true]) (fun _ => [])
    (ComputableInPolyTime.const ()) (ComputableInPolyTime.const [true])
    (ComputableInPolyTime.const []) (fun _ => rfl)
  have h2 := hSzk (fun _ => ()) (fun _ => [false]) (fun _ => [])
    (ComputableInPolyTime.const ()) (ComputableInPolyTime.const [false])
    (ComputableInPolyTime.const []) (fun _ => rfl)
  have h1' : ComputationallyIndistinguishable (fun _ => PMF.pure [true])
      (fun n => (S n () []).eval) := by
    simpa [zkRealView_leak] using h1
  have h2' : ComputationallyIndistinguishable (fun _ => PMF.pure [false])
      (fun n => (S n () []).eval) := by
    simpa [zkRealView_leak] using h2
  have hn1 : Negligible (fun n => Game.advantage
      (distinguishingGame (PMF.pure [true]) (advTrue n))
      (distinguishingGame (S n () []).eval (advTrue n))) :=
    h1' advTrue isPPT_advTrue
  have hn2 : Negligible (fun n => Game.advantage
      (distinguishingGame (PMF.pure [false]) (advTrue n))
      (distinguishingGame (S n () []).eval (advTrue n))) :=
    h2' advTrue isPPT_advTrue
  have ht1 : Filter.Tendsto (fun n => Game.advantage
      (distinguishingGame (PMF.pure [true]) (advTrue n))
      (distinguishingGame (S n () []).eval (advTrue n))) Filter.atTop (nhds 0) := by
    have h0 := hn1 0
    simpa using h0
  have ht2 : Filter.Tendsto (fun n => Game.advantage
      (distinguishingGame (PMF.pure [false]) (advTrue n))
      (distinguishingGame (S n () []).eval (advTrue n))) Filter.atTop (nhds 0) := by
    have h0 := hn2 0
    simpa using h0
  have ev1 : ∀ᶠ n in Filter.atTop, Game.advantage
      (distinguishingGame (PMF.pure [true]) (advTrue n))
      (distinguishingGame (S n () []).eval (advTrue n)) < (1 / 2 : ℝ≥0) :=
    ht1.eventually (Iio_mem_nhds (show (0 : ℝ≥0) < 1 / 2 by norm_num))
  have ev2 : ∀ᶠ n in Filter.atTop, Game.advantage
      (distinguishingGame (PMF.pure [false]) (advTrue n))
      (distinguishingGame (S n () []).eval (advTrue n)) < (1 / 2 : ℝ≥0) :=
    ht2.eventually (Iio_mem_nhds (show (0 : ℝ≥0) < 1 / 2 by norm_num))
  obtain ⟨n, hn1n, hn2n⟩ := (ev1.and ev2).exists
  have e1 : Game.advantage (distinguishingGame (PMF.pure [true]) (advTrue n))
        (distinguishingGame (S n () []).eval (advTrue n))
      = nndist 1 (distinguishingGame (S n () []).eval (advTrue n)).succProbability := by
    simp only [Game.advantage, succProb_true]
  have e2 : Game.advantage (distinguishingGame (PMF.pure [false]) (advTrue n))
        (distinguishingGame (S n () []).eval (advTrue n))
      = nndist 0 (distinguishingGame (S n () []).eval (advTrue n)).succProbability := by
    simp only [Game.advantage, succProb_false]
  rw [e1] at hn1n
  rw [e2] at hn2n
  have d1 : dist (1 : ℝ≥0) (distinguishingGame (S n () []).eval (advTrue n)).succProbability
      < (1 / 2 : ℝ) := by
    have hcoe := NNReal.coe_lt_coe.mpr hn1n
    rw [coe_nndist] at hcoe
    simpa using hcoe
  have d2 : dist (0 : ℝ≥0) (distinguishingGame (S n () []).eval (advTrue n)).succProbability
      < (1 / 2 : ℝ) := by
    have hcoe := NNReal.coe_lt_coe.mpr hn2n
    rw [coe_nndist] at hcoe
    simpa using hcoe
  rw [NNReal.dist_eq] at d1 d2
  simp only [NNReal.coe_one, NNReal.coe_zero, zero_sub, abs_neg] at d1 d2
  linarith [(abs_lt.mp d1).2, (abs_lt.mp d2).2]

/-! ### 4. Capstone receipt (per-conjunct stamps; no grade merge) -/

/-- **GM-1 RECEIPT:** the banked Aux => Generable direction, the restricted
Generable => Aux-on-generable-families subcase, the refutation of the leaky
candidate at Generable grade, and the vacuous both-predicates system, over
the ACTUAL upstream definitions. No full Generable => Aux implication over
arbitrary polynomially-bounded families appears; generable != aux != full ZK
in every conjunct. -/
theorem generableAuxReceipt :
    (∀ {α : Type} {enc : α ↪ List Bool}
      {prover : ℕ → α → List Bool → Prover Unit}
      {isWitness : α → List Bool → Bool},
      AuxiliaryInputZeroKnowledge enc prover isWitness →
      GenerableZeroKnowledge enc prover isWitness) ∧
    (∀ {α : Type} {enc : α ↪ List Bool}
      {prover : ℕ → α → List Bool → Prover Unit}
      {isWitness : α → List Bool → Bool},
      GenerableZeroKnowledge enc prover isWitness →
      ∀ Vstar : ℕ → α → List Bool → Cslib.Probability.WordOracleComp Unit (List Bool),
        Cslib.Probability.IsOraclePPTOn (encInstanceAuxInput enc) encBits
          (fun ⟨n, a, z⟩ => Vstar n a z) →
        ∃ S : ℕ → α → List Bool → Cslib.ProbComp (List Bool),
          Cslib.Probability.IsPPTOn (encInstanceAuxInput enc) encBits
            (fun ⟨n, a, z⟩ => S n a z) ∧
          ∀ (a : ℕ → α) (w z z' : ℕ → List Bool),
            ComputableInPolyTime a encUnary enc →
            ComputableInPolyTime w encUnary encBits →
            ComputableInPolyTime z encUnary encBits →
            ComputableInPolyTime z' encUnary encBits →
            (∀ n, isWitness (a n) (w n) = true) →
            ∀ adversary : ZKDistinguisher α, adversary.IsPPT enc →
              Negligible (fun n => Game.advantage
                (distinguishingGame (zkRealView (prover n (a n) (w n)) (Vstar n (a n) (z n)))
                  (adversary n (a n) (z' n)))
                (distinguishingGame (S n (a n) (z n)).eval
                  (adversary n (a n) (z' n))))) ∧
    ¬ GenerableZeroKnowledge encU proverU isWitnessU ∧
    (GenerableZeroKnowledge encU proverU falseWitnessU ∧
     AuxiliaryInputZeroKnowledge encU proverU falseWitnessU) :=
  ⟨fun h => aux_imp_gen_upstream h,
   fun h => gen_aux_on_generable h,
   leak_not_generable,
   falseWitness_gen_aux⟩

/-! ### THE AXIOM AUDIT (0 sorryAx target; profile reported per declaration) -/

#print axioms isOraclePPTOn_VstarU
#print axioms zkRealView_leak
#print axioms isPPT_advTrue
#print axioms succProb_true
#print axioms succProb_false
#print axioms aux_imp_gen_upstream
#print axioms gen_aux_on_generable
#print axioms falseWitness_gen_aux
#print axioms leak_not_generable
#print axioms generableAuxReceipt

#check @generableAuxReceipt

end GenerableAuxToy
