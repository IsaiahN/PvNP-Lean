import SlotIIAtom
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr

/-!
# B4 equivalence/implication skeleton (shadow only)

CONDITIONAL-ON-FRONTIER-TIER-A through loop_bridgeequiv_04. No
P=NP claim, no P!=NP claim, no circuit lower bound claim of our
own. Sections 1-17 are implications whose hypotheses are named
fields/arguments. Section 18-20 (loop_bridgeequiv_05, post-bump):
the clone module is imported in-repo and the final theorem
`bridge_equiv_prog_instance_v4` closes the Tier A hypotheses by
application of the imported clone endpoints (no upstream theorem
reproved here; the SepACC0Thr conjunct is exactly the imported
clone separation endpoint transported, labelled Tier A).

Question (room B4, papers/loop_bridgeequiv_01.md): formulate and
kernel-prove (conditionally) the implication from concrete slot
satisfaction + frontier tier input to a named separation statement,
building on the transfer theorems T1/T2/T3 of
`BridgeTransferShadow.lean` (size/steps EMPTY-BY-TRANSFER, consumed
FORCED-SHAPE, checker discharged in its own terms).

What is proved here, conditionally:

- Separation-shape predicates (abstract, Prop-valued): `SepACC0Thr`
  matches the signature shape of the clone's
  `not_forall_NQuasiP_mem_ACC0Thr` (FrontierTierShadow header, Tier A
  companion): a negation of a universal containment over an abstract
  language type with abstract membership predicates. `FastSatShadow`
  and `NoPolySizeShape` carry the Williams Thm 1.3 implication shape
  quoted in papers/loop_williams_sources_01.md ("if satisfiability of
  C-circuits ... can be solved in O(2^n/n^k) time for every c, then
  NTIME[2^n] doesn't have non-uniform polysize C-circuits") as a
  named transfer field, mirroring `ThrThrLowerHyp.transfer` in
  `FrontierTierShadow.lean`.
- `bridge_equiv_conditional`: minimal bridge data (B1 ite-free
  sufficient-fuel grounding field + B3 checker field, both replayed
  minimal forms) + concrete slot satisfaction at the size, steps
  (run-measured), and consumed betas + a Tier A decider hypothesis
  + the named Tier A transfer field imply: no concrete barrier
  instance at the size beta, no concrete barrier instance at the
  steps beta, the forced finite shape at the consumed beta, the
  abstract `SepACC0Thr` conclusion via the transfer field, and the
  B3 checker consequence (`TMConstructivePoly` for any slot with
  the bridge `Qb`). Labelled CONDITIONAL-ON-FRONTIER-TIER-A.
- `bridge_equiv_contrapositive`: the contrapositive direction of
  the same transfer field (no `SepACC0Thr` implies no Tier A decider
  hypothesis), so the skeleton records both directions of the
  named field and nothing more.

Attribution (shadow files are not importable libraries; minimal
defs are replayed with attribution, sister files read-only and not
edited): `AccThrDeciderHyp` shape replayed from
`FrontierTierShadow.lean`; `Circ`/`evalC`/`sizeC` gadgets, pump
lemmas, attainability gadgets (`exists_empty_size_queries`,
`exists_empty_steps`), `branchCirc` facts, and the T1/T2 fired
patterns (`size_no_barrier`, `steps_no_barrier`,
`consumed_forced_shape`, `finite_false_generic`, `CheckerOf`)
replayed from `BridgeTransferShadow.lean`; `CircBetaSlot` /
`CircBetaBarrierSlot` field shapes replayed from
`BridgeCandidateShadow.lean` (the `bridgeCandidate` form); the B1
sufficient-fuel field shape replayed from
`BridgeTransferShadow.lean` loop_04/05 update
(`SufficientFuelBridgeData.grounded_sufficientFuel`, restricted to
the ite-free fragment per loop_bridgetransfer_05). `SlotIIAtom` is
imported. The clone binding (`AccThrCircuit`, `NQuasiP`, `ACC0Thr`)
is NOT imported and NOT reproved here.
-/

namespace BridgeEquivShadow

open SlotIIAtom

/-! ## 1. Separation shapes (abstract, Prop-valued) -/

/-- Clone-shaped separation statement (Tier A companion signature
`not_forall_NQuasiP_mem_ACC0Thr`, FrontierTierShadow header):
not every language in the quasi-polynomial-time-like predicate is
in the ACC0Thr-like predicate. Abstract over the language type and
both membership predicates; the clone types are not imported. -/
def SepACC0Thr (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNQuasiP L → memACC0Thr L

/-- Abstract negated polysize shape (Williams Thm 1.3 conclusion
shape, mirroring `Tc0SeparationShape` / `NoPolySizeShape`):
some size level has no representation under `hasPoly`. -/
def NoPolySizeShape (hasPoly : Nat → Prop) : Prop :=
  ¬ ∀ n, hasPoly n

/-- Skeleton shadow of the Williams Thm 1.3 fast-SAT hypothesis
form: some `k > 0` and constant `M` with runtime at most
`M * 2^n / (n+2)^k` (the `+2` guard avoids division by zero at
`n = 0`; the `O(.)` content of the quoted form "solved in
O(2^n/n^k) time for every c" is NOT reproduced or proved here,
following the `CappRuntimeShape` disclaimer pattern of
FrontierTierShadow). -/
def FastSatShadow (t : Nat → Nat) : Prop :=
  ∃ (k M : Nat), 0 < k ∧ ∀ n,
    (t n : ℝ) ≤ M * (2 : ℝ) ^ n / ((n : ℝ) + 2) ^ k

/-! ## Tier A decider hypothesis (FrontierTierShadow replay) -/

/-- `AccThrDeciderHyp`, replayed in shape from
`FrontierTierShadow.lean` (Tier A port of the clone
`exists_accThrSAT_decider` signature): DECISION form only, no
counting field. Named hypothesis, not proved here. -/
structure AccThrDeciderHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) where
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
      (∀ c, decideSAT c = true ↔ evalSat c) ∧
      ∃ M : Nat, ∀ c,
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

/-- Named Tier A transfer field (mirrors `ThrThrLowerHyp.transfer`
of FrontierTierShadow at Tier A): the Tier A decider hypothesis
implies the clone-shaped separation statement. The Williams-method
content (simulation + nondeterministic time hierarchy, quoted in
loop_williams_sources_01.md) is carried by this named field, not
proved here. -/
structure AccThrSepTransferHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) where
  transfer : AccThrDeciderHyp CircT inputLen evalSat →
    SepACC0Thr Lang memNQuasiP memACC0Thr

/-- Named Williams-shape transfer field (mirrors
`ThrThrLowerHyp.transfer` at the Thm 1.3 shape): fast SAT shadow
implies no polysize shape. Named, not inhabited here. -/
structure WilliamsSepTransferHyp (t : Nat → Nat) (hasPoly : Nat → Prop) where
  transfer : FastSatShadow t → NoPolySizeShape hasPoly

/-- CONDITIONAL-ON-FRONTIER-TIER-A derivation: the Tier A decider
hypothesis plus the named transfer field give `SepACC0Thr`. -/
theorem sepACC0Thr_of_tierA {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type} {memNQuasiP : Lang → Prop}
    {memACC0Thr : Lang → Prop}
    (htransfer : AccThrSepTransferHyp CircT inputLen evalSat Lang
      memNQuasiP memACC0Thr)
    (htierA : AccThrDeciderHyp CircT inputLen evalSat) :
    SepACC0Thr Lang memNQuasiP memACC0Thr :=
  htransfer.transfer htierA

/-- Contrapositive direction of the same named field: if the
separation shape fails, no Tier A decider hypothesis can hold
together with the transfer field. -/
theorem not_tierA_of_not_sep {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type} {memNQuasiP : Lang → Prop}
    {memACC0Thr : Lang → Prop}
    (htransfer : AccThrSepTransferHyp CircT inputLen evalSat Lang
      memNQuasiP memACC0Thr)
    (hnotsep : ¬ SepACC0Thr Lang memNQuasiP memACC0Thr) :
    ¬ AccThrDeciderHyp CircT inputLen evalSat :=
  fun hd => hnotsep (htransfer.transfer hd)

/-- CONDITIONAL derivation from the named Williams-shape field
only (Thm 1.3 shape): fast SAT shadow implies no polysize shape. -/
theorem williams_sep_conditional {t : Nat → Nat} {hasPoly : Nat → Prop}
    (H : WilliamsSepTransferHyp t hasPoly) (h : FastSatShadow t) :
    NoPolySizeShape hasPoly :=
  H.transfer h

/-! ## 2. Minimal bridge data (B1 fragment + B3 checker)

Replayed minimal fields of `BridgeData` (BridgeTransferShadow),
per room spec: B1 in the ite-free sufficient-fuel form of
loop_bridgetransfer_05 (the prog discharge on that fragment is
sister-side, `CircApp.prog_tmCost_iteFree` there; here the field is
a named hypothesis, and the general lazy completion is the named
gap GAP_LAZY in the record), and B3 as a hypothesis-field, discharged
here only in T3's own terms (`tmConstructivePoly_min` below). -/

/-- B3 checker shape in the instantiation's own terms (replayed
from `BridgeTransferShadow.CheckerOf`). -/
def CheckerOf (Qb : Cost → Bool) : Prop :=
  ∃ (chk : OCode) (p : Polynomial Nat),
    ∀ c : Cost, ∃ (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q)
      ∧ (out = 0 ↔ Qb c = true)

/-- Minimal bridge data: coding retraction, Boolean cost, `Qb`,
the ite-free fragment predicate on `Alg`, B1 in sufficient-fuel
form restricted to that fragment, and the B3 checker field. No
universality/status fields are carried: those enter the fired
theorems below through the concrete slot hypotheses (section 4/5),
exactly as the spectra-side verdicts of BridgeTransferShadow do. -/
structure MinBridgeData where
  Alg : Type
  encode : Alg → OCode × Nat
  decode : OCode × Nat → Alg
  encode_decode : ∀ p, encode (decode p) = p
  costO : (Alg → Bool) → Alg → Cost
  Qb : Cost → Bool
  iteFreeAlg : Alg → Prop
  /-- B1, ite-free sufficient-fuel form (loop_bridgetransfer_05;
  `SufficientFuelBridgeData.grounded_sufficientFuel` shape
  restricted to the fragment named by `iteFreeAlg`). -/
  grounded_iteFree_sufficientFuel : ∀ (O : Alg → Bool) (A : Alg),
    iteFreeAlg A →
    ∃ (F : Nat) (code : OCode),
      costO O A = tmCost (fun n => O (decode (OCode.query, n)))
        F code (encode A).2
  /-- B3 checker field (hypothesis-field, T3 shape). -/
  checker : CheckerOf Qb

/-- B1 field projection (named hypothesis, not a discharge). -/
theorem grounded_iteFree_of_min (B : MinBridgeData) (O : B.Alg → Bool)
    (A : B.Alg) (hA : B.iteFreeAlg A) :
    ∃ (F : Nat) (code : OCode),
      B.costO O A = tmCost (fun n => O (B.decode (OCode.query, n)))
        F code (B.encode A).2 :=
  B.grounded_iteFree_sufficientFuel O A hA

/-- B3 in its own terms (T3 pattern): the checker field is exactly
the `CheckerOf` existential for this `Qb`. -/
theorem checkerOf_min (B : MinBridgeData) : CheckerOf B.Qb :=
  B.checker

/-- B3 into `TMConstructivePoly` for any carrier slot with this
`Qb` (replayed `tmConstructivePoly_of_checkerOf` pattern). -/
theorem tmConstructivePoly_min (B : MinBridgeData) (S : SlotData)
    (hQ : S.Qb = B.Qb) : TMConstructivePoly S := by
  obtain ⟨chk, p, hchk⟩ := B.checker
  refine ⟨chk, p, fun c => ?_⟩
  obtain ⟨out, q, heval, hiff⟩ := hchk c
  exact ⟨out, q, heval, by rw [hQ]; exact hiff⟩

/-! ## 3. Circuit replay (BridgeTransferShadow CircApp, minimal)

`Circ`/`evalC`/`sizeC` and the gadget lemmas needed for the fired
T1/T2 patterns at the size, steps, and consumed betas, replayed
from `BridgeTransferShadow.lean` (CircApp namespace there), with
attribution. Proofs are the sister proofs. -/

namespace CircReplay

inductive Circ where
  | constF : Circ
  | constT : Circ
  | input (i : Nat) : Circ
  | oracleLeaf (k : Nat) : Circ
  | notC (c : Circ) : Circ
  | andC (a b : Circ) : Circ
  | orC (a b : Circ) : Circ
  | oracleOf (c : Circ) : Circ
  | iteC (cond a b : Circ) : Circ
deriving DecidableEq, Repr

def evalC (O a : Nat → Bool) : Circ → Bool × Nat × Nat
  | .constF => (false, 0, 1)
  | .constT => (true, 0, 1)
  | .input i => (a i, 0, 1)
  | .oracleLeaf k => (O k, 1, 1)
  | .notC c =>
    let r := evalC O a c
    (!r.1, r.2.1, r.2.2 + 1)
  | .andC x y =>
    let r1 := evalC O a x
    let r2 := evalC O a y
    (r1.1 && r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .orC x y =>
    let r1 := evalC O a x
    let r2 := evalC O a y
    (r1.1 || r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .oracleOf c =>
    let r := evalC O a c
    (O (if r.1 then 1 else 0), r.2.1 + 1, r.2.2 + 1)
  | .iteC cond x y =>
    let r := evalC O a cond
    let r2 := if r.1 then evalC O a x else evalC O a y
    (r2.1, r.2.1 + r2.2.1, r.2.2 + r2.2.2 + 1)

def queriesOf (O a : Nat → Bool) (c : Circ) : Nat := (evalC O a c).2.1

def stepsOf (O a : Nat → Bool) (c : Circ) : Nat := (evalC O a c).2.2

def sizeC : Circ → Nat
  | .constF => 1
  | .constT => 1
  | .input _ => 1
  | .oracleLeaf _ => 1
  | .notC c => 1 + sizeC c
  | .andC x y => 1 + sizeC x + sizeC y
  | .orC x y => 1 + sizeC x + sizeC y
  | .oracleOf c => 1 + sizeC c
  | .iteC cond x y => 1 + sizeC cond + sizeC x + sizeC y

/-- Ite-free fragment predicate (no `iteC` node), replayed from
BridgeTransferShadow CircApp. -/
def iteFree : Circ → Bool
  | .constF => true
  | .constT => true
  | .input _ => true
  | .oracleLeaf _ => true
  | .notC c => iteFree c
  | .andC a b => iteFree a && iteFree b
  | .orC a b => iteFree a && iteFree b
  | .oracleOf c => iteFree c
  | .iteC _ _ _ => false

theorem sizeC_pos : ∀ c : Circ, 1 ≤ sizeC c := by
  intro c
  cases c <;> simp [sizeC] <;> omega

theorem queries_le_steps (O a : Nat → Bool) :
    ∀ c : Circ, queriesOf O a c ≤ stepsOf O a c := by
  intro c
  induction c with
  | constF => simp [queriesOf, stepsOf, evalC]
  | constT => simp [queriesOf, stepsOf, evalC]
  | input i => simp [queriesOf, stepsOf, evalC]
  | oracleLeaf k => simp [queriesOf, stepsOf, evalC]
  | notC c ih =>
    simp only [queriesOf, stepsOf] at ih
    simp only [queriesOf, stepsOf, evalC]
    omega
  | andC x y ihx ihy =>
    simp only [queriesOf, stepsOf] at ihx ihy
    simp only [queriesOf, stepsOf, evalC]
    omega
  | orC x y ihx ihy =>
    simp only [queriesOf, stepsOf] at ihx ihy
    simp only [queriesOf, stepsOf, evalC]
    omega
  | oracleOf c ih =>
    simp only [queriesOf, stepsOf] at ih
    simp only [queriesOf, stepsOf, evalC]
    omega
  | iteC cond x y ihc ihx ihy =>
    simp only [queriesOf, stepsOf] at ihc ihx ihy
    by_cases h : (evalC O a cond).1 = true
    · simp only [queriesOf, stepsOf, evalC, h, if_true]
      omega
    · have hf : (evalC O a cond).1 = false := by
        cases h2 : (evalC O a cond).1 <;> simp_all
      simp only [queriesOf, stepsOf, evalC, hf, Bool.false_eq_true, if_false]
      omega

theorem queries_le_size (O a : Nat → Bool) :
    ∀ c : Circ, queriesOf O a c ≤ sizeC c := by
  intro c
  induction c with
  | constF => simp [queriesOf, sizeC, evalC]
  | constT => simp [queriesOf, sizeC, evalC]
  | input i => simp [queriesOf, sizeC, evalC]
  | oracleLeaf k => simp [queriesOf, sizeC, evalC]
  | notC c ih =>
    simp only [queriesOf] at ih
    simp only [queriesOf, sizeC, evalC]
    omega
  | andC x y ihx ihy =>
    simp only [queriesOf] at ihx ihy
    simp only [queriesOf, sizeC, evalC]
    omega
  | orC x y ihx ihy =>
    simp only [queriesOf] at ihx ihy
    simp only [queriesOf, sizeC, evalC]
    omega
  | oracleOf c ih =>
    simp only [queriesOf] at ih
    simp only [queriesOf, sizeC, evalC]
    omega
  | iteC cond x y ihc ihx ihy =>
    simp only [queriesOf] at ihc ihx ihy
    by_cases h : (evalC O a cond).1 = true
    · simp only [queriesOf, sizeC, evalC, h, if_true]
      omega
    · have hf : (evalC O a cond).1 = false := by
        cases h2 : (evalC O a cond).1 <;> simp_all
      simp only [queriesOf, sizeC, evalC, hf, Bool.false_eq_true, if_false]
      omega

theorem steps_pos (O a : Nat → Bool) :
    ∀ c : Circ, 1 ≤ stepsOf O a c := by
  intro c
  induction c with
  | constF => simp [stepsOf, evalC]
  | constT => simp [stepsOf, evalC]
  | input i => simp [stepsOf, evalC]
  | oracleLeaf k => simp [stepsOf, evalC]
  | notC c ih =>
    simp only [stepsOf] at ih
    simp only [stepsOf, evalC]
    omega
  | andC x y ihx ihy =>
    simp only [stepsOf] at ihx ihy
    simp only [stepsOf, evalC]
    omega
  | orC x y ihx ihy =>
    simp only [stepsOf] at ihx ihy
    simp only [stepsOf, evalC]
    omega
  | oracleOf c ih =>
    simp only [stepsOf] at ih
    simp only [stepsOf, evalC]
    omega
  | iteC cond x y ihc ihx ihy =>
    simp only [stepsOf] at ihc ihx ihy
    by_cases h : (evalC O a cond).1 = true
    · simp only [stepsOf, evalC, h]
      omega
    · have hf : (evalC O a cond).1 = false := by
        cases h2 : (evalC O a cond).1 <;> simp_all
      simp only [stepsOf, evalC, hf]
      omega

def oracleChain : Nat → Circ
  | 0 => .oracleLeaf 0
  | n + 1 => .oracleOf (oracleChain n)

theorem oracleChain_size : ∀ n, sizeC (oracleChain n) = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [oracleChain, sizeC, ih]; omega

theorem oracleChain_queries (O a : Nat → Bool) :
    ∀ n, queriesOf O a (oracleChain n) = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [queriesOf] at ih
    simp only [oracleChain, queriesOf, evalC]
    omega

theorem oracleChain_steps (O a : Nat → Bool) :
    ∀ n, stepsOf O a (oracleChain n) = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stepsOf] at ih
    simp only [oracleChain, stepsOf, evalC]
    omega

def notChain : Nat → Circ → Circ
  | 0, c => c
  | n + 1, c => .notC (notChain n c)

theorem notChain_size (n : Nat) (c : Circ) :
    sizeC (notChain n c) = sizeC c + n := by
  induction n generalizing c with
  | zero => simp [notChain]
  | succ n ih => simp [notChain, sizeC, ih]; omega

theorem notChain_queries (O a : Nat → Bool) (n : Nat) (c : Circ) :
    queriesOf O a (notChain n c) = queriesOf O a c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have h := ih c
    simp only [queriesOf] at h
    simp only [notChain, queriesOf, evalC]
    exact h

theorem notChain_steps (O a : Nat → Bool) (n : Nat) (c : Circ) :
    stepsOf O a (notChain n c) = stepsOf O a c + n := by
  induction n generalizing c with
  | zero => simp [notChain]
  | succ n ih =>
    have h := ih c
    simp only [stepsOf] at h
    simp only [notChain, stepsOf, evalC]
    omega

def emptyO : Nat → Bool := fun _ => false

def falseA : Nat → Bool := fun _ => false

theorem exists_empty_size_queries {K q : Nat} (hK : 1 ≤ K) (hq : q ≤ K) :
    ∃ c, sizeC c = K ∧ queriesOf emptyO falseA c = q := by
  cases q with
  | zero =>
    refine ⟨notChain (K - 1) .constF, ?_, ?_⟩
    · rw [notChain_size]; simp [sizeC]; omega
    · rw [notChain_queries]; rfl
  | succ q =>
    refine ⟨notChain (K - (q + 1)) (oracleChain q), ?_, ?_⟩
    · rw [notChain_size, oracleChain_size]; omega
    · rw [notChain_queries, oracleChain_queries]

theorem exists_empty_steps {t q : Nat} (ht : 1 ≤ t) (hq : q ≤ t) :
    ∃ c, stepsOf emptyO falseA c = t ∧ queriesOf emptyO falseA c = q := by
  cases q with
  | zero =>
    refine ⟨notChain (t - 1) .constF, ?_, ?_⟩
    · rw [notChain_steps]; simp [stepsOf, evalC]; omega
    · rw [notChain_queries]; rfl
  | succ q =>
    refine ⟨notChain (t - (q + 1)) (oracleChain q), ?_, ?_⟩
    · rw [notChain_steps, oracleChain_steps]; omega
    · rw [notChain_queries, oracleChain_queries]

abbrev Obj := Circ × (Nat → Bool)

/-- Frozen size-clock cost (replayed `costκ κsize` pattern). -/
def costSize (O : Nat → Bool) (p : Obj) : Cost :=
  (sizeC p.1, queriesOf O p.2 p.1)

/-- Frozen consumed-clock cost at the empty-run steps beta
(replayed `costκ κcons` pattern). -/
def costCons (O : Nat → Bool) (p : Obj) : Cost :=
  (stepsOf emptyO p.2 p.1, queriesOf O p.2 p.1)

/-- Run-measured steps cost (replayed `costSteps` pattern). -/
def costSteps (O : Nat → Bool) (p : Obj) : Cost :=
  (stepsOf O p.2 p.1, queriesOf O p.2 p.1)

/-- Branching witness (replayed): empty run takes the else branch
(3 steps, 1 query), always-true oracle takes the then branch
(6 queries). -/
def branchCirc : Circ := .iteC (.oracleLeaf 0) (oracleChain 4) .constF

theorem branchCirc_empty_steps : stepsOf emptyO falseA branchCirc = 3 := by
  decide

theorem branchCirc_empty_queries : queriesOf emptyO falseA branchCirc = 1 := by
  decide

theorem branchCirc_oracle_queries :
    queriesOf (fun _ => true) falseA branchCirc = 6 := by
  decide

/-- B1 sufficient-fuel grounding on the ite-free fragment at the
size cost, by definition (frozen-beta form, sufficient fuel `F`
given by the beta itself; the prog-grade tmCost discharge on this
fragment is sister-side `prog_tmCost_iteFree`, not replayed here). -/
theorem grounded_size_iteFree (O : Nat → Bool) (p : Obj)
    (_h : iteFree p.1 = true) :
    ∃ F : Nat, costSize O p = (F, queriesOf O p.2 p.1) :=
  ⟨sizeC p.1, rfl⟩

/-- B1 sufficient-fuel grounding on the ite-free fragment at the
consumed cost, by definition (same label as above). -/
theorem grounded_cons_iteFree (O : Nat → Bool) (p : Obj)
    (_h : iteFree p.1 = true) :
    ∃ F : Nat, costCons O p = (F, queriesOf O p.2 p.1) :=
  ⟨stepsOf emptyO p.2 p.1, rfl⟩

end CircReplay

/-! ## 4. Concrete slot satisfaction hypotheses

Field shapes replayed from `BridgeCandidateShadow.lean`
(`CircBetaSlot` / `CircBetaBarrierSlot`, the `bridgeCandidate`
form): a frozen-beta slot with cost consistency
`oracleCost O p = (beta p, queriesOf O p.2 p.1)`, universality,
cheap violator, and (barrier grade) breaking witnesses plus
bounded violators. Carried here as hypotheses (structures passed
to the theorems), not as an instance claim. The steps beta uses
the run-measured consistency form of `BridgeTransferShadow`'s
`steps_no_barrier`: the frozen form for the steps cost is FALSE
there (`b1_steps_not_frozen`), so no frozen steps slot is stated. -/

open CircReplay in
/-- Frozen-beta slot satisfaction (bridgeCandidate form, replayed
field shape from BridgeCandidateShadow.CircBetaSlot). -/
structure CircBetaSlot where
  beta : CircReplay.Obj → Nat
  oracleCost : (Nat → Bool) → CircReplay.Obj → Cost
  Qb : Cost → Bool
  f : Cost
  cost_consistent : ∀ (O : Nat → Bool) (p : CircReplay.Obj),
    oracleCost O p = (beta p, CircReplay.queriesOf O p.2 p.1)
  universalProofTM : ∀ p, Qb (oracleCost CircReplay.emptyO p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)

/-- Barrier-grade frozen-beta slot (bridgeCandidate form, replayed
from BridgeCandidateShadow.CircBetaBarrierSlot, minus the
algebraic-cost fields not needed for the fired patterns here). -/
structure CircBetaBarrierSlot extends CircBetaSlot where
  breakRel : ∃ (O : Nat → Bool) (p : CircReplay.Obj),
    Qb (oracleCost O p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- Run-measured steps slot satisfaction: cost consistency is the
run-measured pair `(stepsOf O-report, queries)` (no frozen beta),
plus universality and the cheap-violator fields. Hypothesis form
only; the frozen steps form is refuted sister-side. -/
structure CircStepsSlotSat where
  oracleCost : (Nat → Bool) → CircReplay.Obj → Cost
  Qb : Cost → Bool
  cost_runmeasured : ∀ (O : Nat → Bool) (p : CircReplay.Obj),
    oracleCost O p =
      (CircReplay.stepsOf O p.2 p.1, CircReplay.queriesOf O p.2 p.1)
  universalProofTM : ∀ p, Qb (oracleCost CircReplay.emptyO p) = true

/-! ## 5. Fired T1/T2 patterns over the slot hypotheses -/

/-- Finite false set from a bounded-violators bound (replayed
`finite_false_generic` of BridgeTransferShadow). -/
theorem finite_false_generic (Qb : Cost → Bool) {N : Nat}
    (hN : ∀ c : Cost, N ≤ bits c + actions c → Qb c = true) :
    {c : Cost | Qb c = false}.Finite := by
  apply Set.Finite.subset (Finset.finite_toSet (Finset.range N ×ˢ Finset.range N))
  intro c hc
  have hfalse : Qb c = false := hc
  have hlt : c.1 + c.2 < N := by
    by_contra hge
    push_neg at hge
    have htrue := hN c hge
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  show c ∈ ↑(Finset.range N ×ˢ Finset.range N)
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨by omega, by omega⟩

/-- EMPTY at the size beta (T1 pattern fired through slot fields):
a frozen-beta slot at the size beta (`beta p = sizeC p.1`) with
universality has no breaking oracle witness. Attainability is the
replayed gadget (`exists_empty_size_queries` +
`queries_le_size`); literal `RichPadC κsize` is FALSE sister-side,
so this is the breaking-form substitute, exactly as
`size_no_barrier` of BridgeTransferShadow. -/
theorem size_no_barrier_of_slot (S : CircBetaSlot)
    (hβ : ∀ p, S.beta p = CircReplay.sizeC p.1) :
    ¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      S.Qb (S.oracleCost O p) = false := by
  rintro ⟨O, p, hb⟩
  have hq : CircReplay.queriesOf O p.2 p.1 ≤ CircReplay.sizeC p.1 :=
    CircReplay.queries_le_size O p.2 p.1
  have hK : 1 ≤ CircReplay.sizeC p.1 := CircReplay.sizeC_pos p.1
  obtain ⟨c', hsize, hq'⟩ :=
    CircReplay.exists_empty_size_queries (K := CircReplay.sizeC p.1)
      (q := CircReplay.queriesOf O p.2 p.1) hK hq
  have huniv' := S.universalProofTM (c', CircReplay.falseA)
  have hcost : S.oracleCost CircReplay.emptyO (c', CircReplay.falseA)
      = S.oracleCost O p := by
    rw [S.cost_consistent, S.cost_consistent, hβ, hβ]
    exact Prod.ext hsize hq'
  rw [hcost] at huniv'
  rw [hb] at huniv'
  exact Bool.false_ne_true huniv'

/-- EMPTY at the steps beta, run-measured form (T1 pattern fired
through the run-measured slot hypothesis): no breaking oracle
witness. Attainability is the replayed gadget
(`exists_empty_steps` + `queries_le_steps`); the frozen-beta B1
hypothesis is FALSE sister-side and is not used. -/
theorem steps_no_barrier_of_slot (S : CircStepsSlotSat) :
    ¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      S.Qb (S.oracleCost O p) = false := by
  rintro ⟨O, p, hb⟩
  have ht : 1 ≤ CircReplay.stepsOf O p.2 p.1 :=
    CircReplay.steps_pos O p.2 p.1
  have hq : CircReplay.queriesOf O p.2 p.1 ≤ CircReplay.stepsOf O p.2 p.1 :=
    CircReplay.queries_le_steps O p.2 p.1
  obtain ⟨c', hsteps, hqueries⟩ :=
    CircReplay.exists_empty_steps ht hq
  have huniv' := S.universalProofTM (c', CircReplay.falseA)
  have hcost : S.oracleCost CircReplay.emptyO (c', CircReplay.falseA)
      = S.oracleCost O p := by
    rw [S.cost_runmeasured, S.cost_runmeasured]
    exact Prod.ext hsteps hqueries
  rw [hcost] at huniv'
  rw [hb] at huniv'
  exact Bool.false_ne_true huniv'

/-- FORCED-SHAPE bundle at the consumed beta (replayed conclusion
shape of `consumed_forced_shape` of BridgeTransferShadow, over a
barrier slot): finite false set, the concrete gap point `(3, 6)`
oracle-attained, no empty witness in the beta-3 fiber, the cheap
violator, and bounded break-witness costs. -/
def ConsumedForcedShape (S : CircBetaBarrierSlot) : Prop :=
  {c : Cost | S.Qb c = false}.Finite
  ∧ (∃ (O : Nat → Bool) (p : CircReplay.Obj), S.oracleCost O p = (3, 6))
  ∧ (∀ p, S.beta p = 3 →
      S.oracleCost CircReplay.emptyO p ≠ (3, 6))
  ∧ S.Qb S.f = false ∧ bits S.f ≤ 1 ∧ actions S.f ≤ 1
  ∧ ∃ N, ∀ (O : Nat → Bool) (p : CircReplay.Obj),
      S.Qb (S.oracleCost O p) = false →
      bits (S.oracleCost O p) + actions (S.oracleCost O p) < N

/-- FORCED-SHAPE at the consumed beta, fired through barrier-slot
fields at `beta p = stepsOf emptyO p.2 p.1` (T2 pattern; the
separated consumed clock is sister-proved, replayed here only as
the named beta-identification hypothesis `hβ`). -/
theorem consumed_forced_shape_of_slot (S : CircBetaBarrierSlot)
    (hβ : ∀ p, S.beta p = CircReplay.stepsOf CircReplay.emptyO p.2 p.1) :
    ConsumedForcedShape S := by
  obtain ⟨N, hN⟩ := S.boundedViolators
  refine ⟨finite_false_generic S.Qb hN, ?_, ?_, S.hf_notQ, S.hf_cheap.1,
    S.hf_cheap.2, N, ?_⟩
  · refine ⟨fun _ => true, (CircReplay.branchCirc, CircReplay.falseA), ?_⟩
    rw [S.cost_consistent, hβ]
    exact Prod.ext CircReplay.branchCirc_empty_steps
      CircReplay.branchCirc_oracle_queries
  · intro p' hβp' hcontra
    have hle := CircReplay.queries_le_steps CircReplay.emptyO p'.2 p'.1
    rw [S.cost_consistent] at hcontra
    have hq : CircReplay.queriesOf CircReplay.emptyO p'.2 p'.1 = 6 :=
      congrArg Prod.snd hcontra
    have hβ3 : CircReplay.stepsOf CircReplay.emptyO p'.2 p'.1 = 3 := by
      rw [← hβ p']; exact hβp'
    omega
  · intro O p hb
    by_contra hge
    push_neg at hge
    have htrue := hN (S.oracleCost O p) hge
    rw [hb] at htrue
    exact Bool.false_ne_true htrue

/-! ## 6. Main conditional implication (B4 skeleton) -/

/-- B4 CONDITIONAL-ON-FRONTIER-TIER-A implication skeleton:
minimal bridge data (B1 ite-free sufficient-fuel field, B3 checker
field) + concrete slot satisfaction at the size beta, the steps
beta (run-measured), and the consumed beta (barrier grade) + the
Tier A decider hypothesis + the named Tier A transfer field imply
the conjunction: no concrete barrier instance at the size beta,
none at the steps beta, the forced finite shape at the consumed
beta, the abstract `SepACC0Thr` separation statement (via the
transfer field only), and the B3 checker consequence. Hypotheses
are named in the statement; no unconditional separation is claimed.
The B1 field enters as part of the named bundle (its fragment
discharge is sister-side); the fired components use the slot
fields and the replayed attainability gadgets. -/
theorem bridge_equiv_conditional {CircT : Type} {inputLenT : CircT → Nat}
    {evalSatT : CircT → Prop} {LangT : Type} {memNQuasiPT : LangT → Prop}
    {memACC0ThrT : LangT → Prop}
    (B : MinBridgeData)
    (Ssize : CircBetaSlot)
    (hβsize : ∀ p, Ssize.beta p = CircReplay.sizeC p.1)
    (Ssteps : CircStepsSlotSat)
    (Scons : CircBetaBarrierSlot)
    (hβcons : ∀ p, Scons.beta p =
      CircReplay.stepsOf CircReplay.emptyO p.2 p.1)
    (htierA : AccThrDeciderHyp CircT inputLenT evalSatT)
    (htransfer : AccThrSepTransferHyp CircT inputLenT evalSatT LangT
      memNQuasiPT memACC0ThrT) :
    (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      Ssize.Qb (Ssize.oracleCost O p) = false)
    ∧ (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      Ssteps.Qb (Ssteps.oracleCost O p) = false)
    ∧ ConsumedForcedShape Scons
    ∧ SepACC0Thr LangT memNQuasiPT memACC0ThrT
    ∧ ∀ S : SlotData, S.Qb = B.Qb → TMConstructivePoly S :=
  ⟨size_no_barrier_of_slot Ssize hβsize,
   steps_no_barrier_of_slot Ssteps,
   consumed_forced_shape_of_slot Scons hβcons,
   sepACC0Thr_of_tierA htransfer htierA,
   fun S hQ => tmConstructivePoly_min B S hQ⟩

/-- Contrapositive companion: under the same named transfer field,
failure of the separation shape rules out the Tier A decider
hypothesis. Together with `sepACC0Thr_of_tierA` this records both
directions of the named field; no equivalence with concrete slot
satisfaction is asserted beyond the conjunction above. -/
theorem bridge_equiv_contrapositive {CircT : Type} {inputLenT : CircT → Nat}
    {evalSatT : CircT → Prop} {LangT : Type} {memNQuasiPT : LangT → Prop}
    {memACC0ThrT : LangT → Prop}
    (htransfer : AccThrSepTransferHyp CircT inputLenT evalSatT LangT
      memNQuasiPT memACC0ThrT)
    (hnotsep : ¬ SepACC0Thr LangT memNQuasiPT memACC0ThrT) :
    ¬ AccThrDeciderHyp CircT inputLenT evalSatT :=
  not_tierA_of_not_sep htransfer hnotsep

#print axioms sepACC0Thr_of_tierA
#print axioms not_tierA_of_not_sep
#print axioms williams_sep_conditional
#print axioms grounded_iteFree_of_min
#print axioms checkerOf_min
#print axioms tmConstructivePoly_min
#print axioms CircReplay.grounded_size_iteFree
#print axioms CircReplay.grounded_cons_iteFree
#print axioms size_no_barrier_of_slot
#print axioms steps_no_barrier_of_slot
#print axioms consumed_forced_shape_of_slot
#print axioms bridge_equiv_conditional
#print axioms bridge_equiv_contrapositive


/-! ## Appendix A (loop_bridgeequiv_02): replayed discharges

Verbatim replays (attribution per block; sister files read-only,
not edited; '#' print lines stripped, reprinted in section 8):
Nat coding + oracle-free fragment + prog/progL/leak machinery from
lean/BridgeTransferShadow.lean CircApp (itself replaying
BridgeCodingShadow loops bridgecoding_01 to _05); pump lemmas from
BridgeTransferShadow (RichnessShadow replay); finite-table checker
construction from lean/FiniteTableCheckerShadow.lean lines 71-640
and 988-991 (loop_fintable_01/03); TM2 table construction from
lean/TM2TableShadow.lean lines 80-548 (loop_tm2table_01/02/03
construction). Instantiations at QbBridge are in section 7 glue. -/

namespace CircReplay

/-! ### Nat coding (BridgeTransferShadow CircApp, from
BridgeCodingShadow section 2 / bridgecoding_01): encode,
decodeAux, decode, decode_encode (B0 forward), injective. -/

/-- Nat coding of Circ, replayed from BridgeCodingShadow section 2: -/
def encode : Circ → Nat
  | .constF => Nat.pair 0 0
  | .constT => Nat.pair 1 0
  | .input i => Nat.pair 2 i
  | .oracleLeaf k => Nat.pair 3 k
  | .notC c => Nat.pair 4 (encode c)
  | .andC a b => Nat.pair 5 (Nat.pair (encode a) (encode b))
  | .orC a b => Nat.pair 6 (Nat.pair (encode a) (encode b))
  | .oracleOf c => Nat.pair 7 (encode c)
  | .iteC cond a b =>
    Nat.pair 8 (Nat.pair (encode a) (Nat.pair (encode b) (encode cond)))

def decodeAux : Nat → Nat → Circ
  | 0, _ => .constF
  | fuel + 1, n =>
    match n.unpair.1 with
    | 0 => .constF
    | 1 => .constT
    | 2 => .input n.unpair.2
    | 3 => .oracleLeaf n.unpair.2
    | 4 => .notC (decodeAux fuel n.unpair.2)
    | 5 => .andC (decodeAux fuel n.unpair.2.unpair.1)
        (decodeAux fuel n.unpair.2.unpair.2)
    | 6 => .orC (decodeAux fuel n.unpair.2.unpair.1)
        (decodeAux fuel n.unpair.2.unpair.2)
    | 7 => .oracleOf (decodeAux fuel n.unpair.2)
    | 8 => .iteC (decodeAux fuel n.unpair.2.unpair.2.unpair.2)
        (decodeAux fuel n.unpair.2.unpair.1)
        (decodeAux fuel n.unpair.2.unpair.2.unpair.1)
    | _ => .constF

/-- Full decoder: fuel `n + 1` at code `n`. -/
def decode (n : Nat) : Circ := decodeAux (n + 1) n

theorem decodeAux_encode : ∀ (fuel : Nat) (c : Circ),
    encode c < fuel → decodeAux fuel (encode c) = c := by
  intro fuel
  induction fuel with
  | zero => intro c hc; omega
  | succ fuel ih =>
    intro c hc
    have htag : ∀ t p : Nat, 1 ≤ t → p < Nat.pair t p := by
      intro t p ht
      have h := Nat.add_le_pair t p
      omega
    cases c with
    | constF =>
      simp only [encode, decodeAux, Nat.unpair_pair]
    | constT =>
      simp only [encode, decodeAux, Nat.unpair_pair]
    | input i =>
      simp only [encode, decodeAux, Nat.unpair_pair]
    | oracleLeaf k =>
      simp only [encode, decodeAux, Nat.unpair_pair]
    | notC c =>
      have hc' : Nat.pair 4 (encode c) < fuel + 1 := hc
      have h1 := htag 4 (encode c) (by norm_num)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih c (by omega)]
    | andC a b =>
      have hc' : Nat.pair 5 (Nat.pair (encode a) (encode b)) < fuel + 1 := hc
      have hparent := htag 5 (Nat.pair (encode a) (encode b)) (by norm_num)
      have h2a := Nat.left_le_pair (encode a) (encode b)
      have h2b := Nat.right_le_pair (encode a) (encode b)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih a (by omega), ih b (by omega)]
    | orC a b =>
      have hc' : Nat.pair 6 (Nat.pair (encode a) (encode b)) < fuel + 1 := hc
      have hparent := htag 6 (Nat.pair (encode a) (encode b)) (by norm_num)
      have h2a := Nat.left_le_pair (encode a) (encode b)
      have h2b := Nat.right_le_pair (encode a) (encode b)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih a (by omega), ih b (by omega)]
    | oracleOf c =>
      have hc' : Nat.pair 7 (encode c) < fuel + 1 := hc
      have h1 := htag 7 (encode c) (by norm_num)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih c (by omega)]
    | iteC cond a b =>
      have hc' : Nat.pair 8
          (Nat.pair (encode a) (Nat.pair (encode b) (encode cond)))
          < fuel + 1 := hc
      have hparent := htag 8
        (Nat.pair (encode a) (Nat.pair (encode b) (encode cond)))
        (by norm_num)
      have h2a := Nat.left_le_pair (encode a)
        (Nat.pair (encode b) (encode cond))
      have hinner := Nat.right_le_pair (encode a)
        (Nat.pair (encode b) (encode cond))
      have hb2 := Nat.left_le_pair (encode b) (encode cond)
      have hbc := Nat.right_le_pair (encode b) (encode cond)
      simp only [encode, decodeAux, Nat.unpair_pair]
      rw [ih cond (by omega), ih a (by omega), ih b (by omega)]

/-- B0 coding retraction (kernel): `decode ∘ encode = id` on `Circ`. -/
theorem decode_encode (c : Circ) : decode (encode c) = c :=
  decodeAux_encode (encode c + 1) c (Nat.lt_succ_self _)

/-- Corollary: `encode` is injective (left inverse `decode`). -/
theorem encode_injective : Function.Injective encode :=
  Function.LeftInverse.injective decode_encode

/-! ### Oracle-free fragment (BridgeTransferShadow CircApp). -/

/-- Oracle-free fragment predicate (no `oracleLeaf`/`oracleOf`). -/
def oracleFree : Circ → Bool
  | .constF => true
  | .constT => true
  | .input _ => true
  | .oracleLeaf _ => false
  | .notC c => oracleFree c
  | .andC a b => oracleFree a && oracleFree b
  | .orC a b => oracleFree a && oracleFree b
  | .oracleOf _ => false
  | .iteC cond a b => oracleFree cond && oracleFree a && oracleFree b

theorem queries_eq_zero_of_oracleFree :
    ∀ (c : Circ), oracleFree c = true → ∀ (O a : Nat → Bool),
      (evalC O a c).2.1 = 0 := by
  intro c
  induction c with
  | constF => intro _ O a; rfl
  | constT => intro _ O a; rfl
  | input i => intro _ O a; rfl
  | oracleLeaf k => intro h; simp [oracleFree] at h
  | notC c ih =>
    intro h O a
    simp only [oracleFree, Bool.and_eq_true] at h
    simp [evalC, ih h O a]
  | andC x y ihx ihy =>
    intro h O a
    simp only [oracleFree, Bool.and_eq_true] at h
    simp [evalC, ihx h.1 O a, ihy h.2 O a]
  | orC x y ihx ihy =>
    intro h O a
    simp only [oracleFree, Bool.and_eq_true] at h
    simp [evalC, ihx h.1 O a, ihy h.2 O a]
  | oracleOf c => intro h; simp [oracleFree] at h
  | iteC cond x y ihc ihx ihy =>
    intro h O a
    simp only [oracleFree, Bool.and_eq_true] at h
    have hc := ihc h.1.1 O a
    have hx := ihx h.1.2 O a
    have hy := ihy h.2 O a
    simp only [evalC]
    cases hcond : (evalC O a cond).1 <;> simp [hc, hx, hy]

/-! ### prog coding at sufficient fuel on the ite-free fragment
(BridgeTransferShadow CircApp; helpers ssign, constNat,
OEvalnQ_mono, prog/negation programs, prog_correct_iteFree,
prog_tmCost_iteFree). The sister iteFree def is not re-included:
this file's CircReplay.iteFree above is the same predicate. -/

/-- Assignment from a Nat code (BridgeInst/BridgeCoding form). -/
def assign (code : Nat) (i : Nat) : Bool := Nat.testBit code i

def bitOf (a i : Nat) : Nat := (a / 2 ^ i) % 2

theorem bitOf_eq (a i : Nat) :
    bitOf a i = (if Nat.testBit a i then 1 else 0) := by
  have h := Nat.mod_lt (a / 2 ^ i) (show 0 < 2 by norm_num)
  unfold bitOf
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split <;> omega

theorem bitOf_le_one (a i : Nat) : bitOf a i ≤ 1 := by
  unfold bitOf
  have h := Nat.mod_lt (a / 2 ^ i) (show 0 < 2 by norm_num)
  omega

/-- `evalC` equation lemmas (the `let`s in the replayed definition
unfold definitionally; stated without `let` for rewriting). -/
theorem evalC_notC (O a : Nat → Bool) (c : Circ) :
    evalC O a (.notC c)
      = (!((evalC O a c).1), (evalC O a c).2.1, (evalC O a c).2.2 + 1) :=
  rfl

theorem evalC_andC (O a : Nat → Bool) (x y : Circ) :
    evalC O a (.andC x y)
      = ((evalC O a x).1 && (evalC O a y).1,
        (evalC O a x).2.1 + (evalC O a y).2.1,
        (evalC O a x).2.2 + (evalC O a y).2.2 + 1) :=
  rfl

theorem evalC_orC (O a : Nat → Bool) (x y : Circ) :
    evalC O a (.orC x y)
      = ((evalC O a x).1 || (evalC O a y).1,
        (evalC O a x).2.1 + (evalC O a y).2.1,
        (evalC O a x).2.2 + (evalC O a y).2.2 + 1) :=
  rfl

theorem evalC_oracleOf (O a : Nat → Bool) (c : Circ) :
    evalC O a (.oracleOf c)
      = (O (if (evalC O a c).1 then 1 else 0),
        (evalC O a c).2.1 + 1, (evalC O a c).2.2 + 1) :=
  rfl

theorem evalC_iteC (O a : Nat → Bool) (cond x y : Circ) :
    evalC O a (.iteC cond x y)
      = ((if (evalC O a cond).1 then evalC O a x else evalC O a y).1,
        (evalC O a cond).2.1
          + (if (evalC O a cond).1 then evalC O a x else evalC O a y).2.1,
        (evalC O a cond).2.2
          + (if (evalC O a cond).1 then evalC O a x else evalC O a y).2.2
          + 1) :=
  rfl

/-- Constant-`k` OCode (succ chain after zero). -/
def constNat : Nat → OCode
  | 0 => .zero
  | k + 1 => .comp .succ (constNat k)

theorem constNat_eval : ∀ (k F : Nat) (O : Nat → Bool), k < F →
    OEvalnQ O F (constNat k) 0 = some (k, 0) := by
  intro k
  induction k with
  | zero =>
    intro F O hF
    cases F with
    | zero => omega
    | succ F' => simp [constNat, OEvalnQ]
  | succ k ih =>
    intro F O hF
    cases F with
    | zero => omega
    | succ F' =>
      have hk : k < F' + 1 := by omega
      have hg : k ≤ F' := by omega
      simp [constNat, OEvalnQ, ih (F' + 1) O hk, hg]

/-- Fuel monotonicity of `OEvalnQ` (success transfers upward). -/
theorem OEvalnQ_mono : ∀ (F₁ F₂ : Nat), F₁ ≤ F₂ →
    ∀ (code : OCode) (x : Nat) (O : Nat → Bool) (r : Nat × Nat),
      OEvalnQ O F₁ code x = some r → OEvalnQ O F₂ code x = some r := by
  intro F₁
  induction F₁ with
  | zero =>
    intro F₂ _ code x O r h
    simp [OEvalnQ] at h
  | succ F₁ ihk =>
    intro F₂ hF code
    cases F₂ with
    | zero => omega
    | succ F₂ =>
      have hF' : F₁ ≤ F₂ := by omega
      induction code with
      | zero =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | succ =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | left =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | right =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | query =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | pair cf cg ihf ihg =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · cases hcf : OEvalnQ O (F₁ + 1) cf x with
          | none => simp [OEvalnQ, hx, hcf] at h
          | some p =>
            obtain ⟨u, qu⟩ := p
            cases hcg : OEvalnQ O (F₁ + 1) cg x with
            | none => simp [OEvalnQ, hx, hcf, hcg] at h
            | some p2 =>
              obtain ⟨v, qv⟩ := p2
              simp [OEvalnQ, hx, hcf, hcg,
                ihf x O (u, qu) hcf, ihg x O (v, qv) hcg,
                show x ≤ F₂ by omega] at h ⊢
              exact h
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · cases hcg : OEvalnQ O (F₁ + 1) cg x with
          | none => simp [OEvalnQ, hx, hcg] at h
          | some p =>
            obtain ⟨u, qu⟩ := p
            cases hcf : OEvalnQ O (F₁ + 1) cf u with
            | none => simp [OEvalnQ, hx, hcg, hcf] at h
            | some p2 =>
              obtain ⟨v, qv⟩ := p2
              have hcg' := ihg x O (u, qu) hcg
              have hcf' := ihf u O (v, qv) hcf
              simp [OEvalnQ, hx, hcg, hcf] at h
              simp [OEvalnQ, show x ≤ F₂ by omega, hcg', hcf']
              exact h
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind] at h
          simp only [OEvalnQ, hx, show Nat.pair a m ≤ F₂ by omega,
            Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind]
          cases hcf : OEvalnQ O (F₁ + 1) cf a with
          | none =>
            cases m with
            | zero => simp [hcf] at h
            | succ y => dsimp only at h; simp [hcf] at h
          | some p =>
            obtain ⟨base, qb⟩ := p
            have hcf' := ihf a O (base, qb) hcf
            cases m with
            | zero => simp [hcf, hcf'] at h ⊢; exact h
            | succ y =>
              cases hprec : OEvalnQ O F₁ (.prec cf cg) (Nat.pair a y) with
              | none => simp [hcf, hprec] at h
              | some pp =>
                obtain ⟨i, qi⟩ := pp
                have hprec' := ihk (F₂) hF' (.prec cf cg) (Nat.pair a y) O (i, qi)
                  hprec
                cases hcg : OEvalnQ O (F₁ + 1) cg (Nat.pair a (Nat.pair y i)) with
                | none => simp [hcf, hprec, hcg] at h
                | some p3 =>
                  obtain ⟨z, qz⟩ := p3
                  have hcg' := ihg (Nat.pair a (Nat.pair y i)) O (z, qz) hcg
                  simp [hcf, hprec, hcg] at h
                  simp [hcf', hprec', hcg']
                  exact h
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind] at h
          simp only [OEvalnQ, hx, show Nat.pair a m ≤ F₂ by omega,
            Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind]
          cases hcf : OEvalnQ O (F₁ + 1) cf (Nat.pair a m) with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨u, qu⟩ := p
            have hcf' := ihf (Nat.pair a m) O (u, qu) hcf
            cases u with
            | zero => simp [hcf, hcf'] at h ⊢; exact h
            | succ u' =>
              cases hrec : OEvalnQ O F₁ (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [hcf, hrec] at h
              | some p3 =>
                obtain ⟨res, qr⟩ := p3
                have hrec' := ihk (F₂) hF' (.rfind' cf) (Nat.pair a (m + 1)) O
                  (res, qr) hrec
                simp [hcf, hrec] at h
                simp [hcf', hrec']
                exact h
        · simp [OEvalnQ, hx] at h

/-- One-bit NOT combiner (prec-based, query-free). -/
def notProg : OCode :=
  .comp (.prec (.comp .succ .zero) .zero) (.pair .zero (.pair .left .right))

/-- One-bit AND combiner on packed `pair va vb` (prec-based). -/
def andProg : OCode :=
  .comp (.prec .zero (.comp .right .left)) (.pair (.pair .left .right) .left)

/-- One-bit OR combiner on packed `pair va vb` (prec-based). -/
def orProg : OCode :=
  .comp (.prec .right (.comp .succ .zero))
    (.pair (.pair .left .right) .left)

/-- Eager ITE selector on packed `pair (pair vx vy) cv` (prec-based;
both branch values are already computed by the pairing code). -/
def iteProg : OCode :=
  .comp (.prec (.comp .right .left) (.comp .left (.comp .left .left)))
    (.pair (.pair .left .right) .right)

theorem OEvalnQ_comp_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F)
    (cf cg : OCode) (x u v qu qv : Nat)
    (hx : x ≤ F - 1) (hu : u ≤ F - 1)
    (hcg : OEvalnQ O F cg x = some (u, qu))
    (hcf : OEvalnQ O F cf u = some (v, qv)) :
    OEvalnQ O F (.comp cf cg) x = some (v, qu + qv) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega, show u ≤ F' by omega, hcg, hcf]

theorem OEvalnQ_pair_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F)
    (cf cg : OCode) (x u v qu qv : Nat) (hx : x ≤ F - 1)
    (hcf : OEvalnQ O F cf x = some (u, qu))
    (hcg : OEvalnQ O F cg x = some (v, qv)) :
    OEvalnQ O F (.pair cf cg) x = some (Nat.pair u v, qu + qv) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega, hcf, hcg]

theorem OEvalnQ_query_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F)
    (u : Nat) (hu : u ≤ F - 1) :
    OEvalnQ O F .query u = some ((if O u then 1 else 0), 1) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show u ≤ F' by omega]

theorem notProg_eval (O : Nat → Bool) (F v : Nat) (hv : v ≤ 1) (hF : 3 ≤ F) :
    OEvalnQ O F notProg v = some (1 - v, 0) := by
  have hqf : notProg.queryFree = true := by decide
  have hbase : OEvalnQ (fun _ => false) 3 notProg v = some (1 - v, 0) := by
    have hp00 : Nat.pair 0 0 = 0 := rfl
    have hp01 : Nat.pair 0 1 = 1 := rfl
    have hu1 : Nat.unpair 1 = (0, 1) := by
      conv_lhs => rw [← hp01]
      exact Nat.unpair_pair 0 1
    interval_cases v <;> simp [notProg, OEvalnQ, hp00, hp01, hu1]
  exact OEvalnQ_mono 3 F hF notProg v O (1 - v, 0)
    ((queryFree_eval_independent 3 notProg hqf v O (fun _ => false)).trans
      hbase)

theorem OEvalnQ_zero_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) : OEvalnQ O F .zero x = some (0, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega]

theorem OEvalnQ_succ_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) : OEvalnQ O F .succ x = some (x + 1, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega]

theorem OEvalnQ_left_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) : OEvalnQ O F .left x = some (x.unpair.1, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega]

theorem OEvalnQ_right_some (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) : OEvalnQ O F .right x = some (x.unpair.2, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ F' by omega]

theorem OEvalnQ_prec_zero_some (O : Nat → Bool) (F' : Nat) (cf cg : OCode)
    (a y q : Nat) (hg : Nat.pair a 0 ≤ F')
    (hcf : OEvalnQ O (F' + 1) cf a = some (y, q)) :
    OEvalnQ O (F' + 1) (.prec cf cg) (Nat.pair a 0) = some (y, q) := by
  simp [OEvalnQ, hg, hcf]

theorem OEvalnQ_prec_one_some (O : Nat → Bool) (F' : Nat) (cf cg : OCode)
    (a base qb i qi z qz : Nat)
    (hg1 : Nat.pair a 1 ≤ F' + 1)
    (hcf : OEvalnQ O (F' + 2) cf a = some (base, qb))
    (hprec : OEvalnQ O (F' + 1) (.prec cf cg) (Nat.pair a 0) = some (i, qi))
    (hcg : OEvalnQ O (F' + 2) cg (Nat.pair a (Nat.pair 0 i)) = some (z, qz)) :
    OEvalnQ O (F' + 2) (.prec cf cg) (Nat.pair a 1)
      = some (z, qb + qi + qz) := by
  unfold OEvalnQ
  simp [hg1, hcf, hprec, hcg, Nat.unpaired, Nat.unpair_pair]

theorem andProg_eval (O : Nat → Bool) (F va vb : Nat)
    (hva : va ≤ 1) (hvb : vb ≤ 1) (hF : 20 ≤ F) :
    OEvalnQ O F andProg (Nat.pair va vb) = some (va * vb, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 20 := ⟨F - 20, by omega⟩
  have pair_le_three : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → Nat.pair a b ≤ 3 := by
    intro a b ha hb
    have hlt := Nat.pair_lt_max_add_one_sq a b
    have hM : max a b ≤ 1 := by omega
    have hsq : (max a b + 1) ^ 2 ≤ 4 :=
      Nat.pow_le_pow_left (show max a b + 1 ≤ 2 by omega) 2
    omega
  have pair_le_fifteen : ∀ a b : Nat, a ≤ 3 → b ≤ 3 → Nat.pair a b ≤ 15 := by
    intro a b ha hb
    have hlt := Nat.pair_lt_max_add_one_sq a b
    have hM : max a b ≤ 3 := by omega
    have hsq : (max a b + 1) ^ 2 ≤ 16 :=
      Nat.pow_le_pow_left (show max a b + 1 ≤ 4 by omega) 2
    omega
  have hA : Nat.pair va vb ≤ 3 := pair_le_three va vb hva hvb
  have hpair : OEvalnQ O (F' + 20) (.pair (.pair .left .right) .left)
      (Nat.pair va vb) = some (Nat.pair (Nat.pair va vb) va, 0) := by
    have h1 := OEvalnQ_pair_some O (F' + 20) (by omega) (.pair .left .right)
      .left (Nat.pair va vb) _ _ _ _ (by omega)
      (OEvalnQ_pair_some O (F' + 20) (by omega) .left .right (Nat.pair va vb)
        _ _ _ _ (by omega)
        (OEvalnQ_left_some O _ (by omega) _ (by omega))
        (OEvalnQ_right_some O _ (by omega) _ (by omega)))
      (OEvalnQ_left_some O _ (by omega) _ (by omega))
    simpa [Nat.unpair_pair] using h1
  show OEvalnQ O (F' + 20) (.comp (.prec .zero (.comp .right .left))
    (.pair (.pair .left .right) .left)) (Nat.pair va vb) = _
  rcases (show va = 0 ∨ va = 1 by omega) with rfl | rfl
  · have hA01 : Nat.pair 0 vb ≤ 1 := by
      interval_cases vb <;> decide
    have hgu : Nat.pair (Nat.pair 0 vb) 0 ≤ 3 :=
      pair_le_three _ _ hA01 (by omega)
    have hprec : OEvalnQ O (F' + 20) (.prec .zero (.comp .right .left))
        (Nat.pair (Nat.pair 0 vb) 0) = some (0, 0) := by
      have hg : Nat.pair (Nat.pair 0 vb) 0 ≤ F' + 19 := by
        have h1 : Nat.pair 0 vb ≤ 1 := by
          interval_cases vb <;> decide
        have h2 := pair_le_three (Nat.pair 0 vb) 0 h1 (by omega)
        omega
      have hcf := OEvalnQ_zero_some O (F' + 20) (by omega) (Nat.pair 0 vb)
        (by omega)
      exact OEvalnQ_prec_zero_some O (F' + 19) _ _ _ _ _ hg hcf
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair hprec]
    simp
  · have hA3 : Nat.pair 1 vb ≤ 3 := pair_le_three 1 vb (by omega) hvb
    have hg1 : Nat.pair (Nat.pair 1 vb) 1 ≤ F' + 19 := by
      have h2 := pair_le_fifteen (Nat.pair 1 vb) 1 hA3 (by omega)
      omega
    have hprec : OEvalnQ O (F' + 20) (.prec .zero (.comp .right .left))
        (Nat.pair (Nat.pair 1 vb) 1) = some (vb, 0) := by
      have hg0 : Nat.pair (Nat.pair 1 vb) 0 ≤ F' + 18 := by
        have h2 := pair_le_fifteen (Nat.pair 1 vb) 0 hA3 (by omega)
        omega
      have hcf : OEvalnQ O (F' + 20) (.zero : OCode) (Nat.pair 1 vb)
          = some (0, 0) :=
        OEvalnQ_zero_some O _ (by omega) _ (by omega)
      have hprec0 : OEvalnQ O (F' + 19) (.prec .zero (.comp .right .left))
          (Nat.pair (Nat.pair 1 vb) 0) = some (0, 0) :=
        OEvalnQ_prec_zero_some O (F' + 18) _ _ _ _ _ hg0
          (OEvalnQ_zero_some O _ (by omega) _ (by omega))
      have hcg : OEvalnQ O (F' + 20) (.comp .right .left)
          (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 0)) = some (vb, 0) := by
        have hu1 : (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 0)).unpair.1 ≤ 3 := by
          simpa [Nat.unpair_pair] using hA3
        have hx1 : Nat.pair (Nat.pair 1 vb) (Nat.pair 0 0) ≤ 15 :=
          pair_le_fifteen _ _ hA3 (by decide)
        have h1 := OEvalnQ_comp_some O (F' + 20) (by omega) .right .left
          (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 0)) _ _ _ _
          (by
            have h2 := pair_le_fifteen (Nat.pair 1 vb) (Nat.pair 0 0) hA3
              (by decide)
            omega)
          (by omega)
          (OEvalnQ_left_some O _ (by omega) _ (by
            have h2 := pair_le_fifteen (Nat.pair 1 vb) (Nat.pair 0 0) hA3
              (by decide)
            omega))
          (OEvalnQ_right_some O _ (by omega) _ (by omega))
        simpa [Nat.unpair_pair] using h1
      have hfin := OEvalnQ_prec_one_some O (F' + 18) _ _ (Nat.pair 1 vb)
        0 0 0 0 vb 0 hg1 hcf hprec0 hcg
      simpa using hfin
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair hprec]
    simp

theorem orProg_eval (O : Nat → Bool) (F va vb : Nat)
    (hva : va ≤ 1) (hvb : vb ≤ 1) (hF : 20 ≤ F) :
    OEvalnQ O F orProg (Nat.pair va vb)
      = some (va + vb - va * vb, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 20 := ⟨F - 20, by omega⟩
  have pair_le_three : ∀ a b : Nat, a ≤ 1 → b ≤ 1 → Nat.pair a b ≤ 3 := by
    intro a b ha hb
    have hlt := Nat.pair_lt_max_add_one_sq a b
    have hM : max a b ≤ 1 := by omega
    have hsq : (max a b + 1) ^ 2 ≤ 4 :=
      Nat.pow_le_pow_left (show max a b + 1 ≤ 2 by omega) 2
    omega
  have pair_le_fifteen : ∀ a b : Nat, a ≤ 3 → b ≤ 3 → Nat.pair a b ≤ 15 := by
    intro a b ha hb
    have hlt := Nat.pair_lt_max_add_one_sq a b
    have hM : max a b ≤ 3 := by omega
    have hsq : (max a b + 1) ^ 2 ≤ 16 :=
      Nat.pow_le_pow_left (show max a b + 1 ≤ 4 by omega) 2
    omega
  have hA : Nat.pair va vb ≤ 3 := pair_le_three va vb hva hvb
  have hpair : OEvalnQ O (F' + 20) (.pair (.pair .left .right) .left)
      (Nat.pair va vb) = some (Nat.pair (Nat.pair va vb) va, 0) := by
    have h1 := OEvalnQ_pair_some O (F' + 20) (by omega) (.pair .left .right)
      .left (Nat.pair va vb) _ _ _ _ (by omega)
      (OEvalnQ_pair_some O (F' + 20) (by omega) .left .right (Nat.pair va vb)
        _ _ _ _ (by omega)
        (OEvalnQ_left_some O _ (by omega) _ (by omega))
        (OEvalnQ_right_some O _ (by omega) _ (by omega)))
      (OEvalnQ_left_some O _ (by omega) _ (by omega))
    simpa [Nat.unpair_pair] using h1
  have hcfA : ∀ (G : Nat), 1 ≤ G →
      Nat.pair va vb ≤ G - 1 →
      OEvalnQ O G (.right : OCode) (Nat.pair va vb) = some (vb, 0) := by
    intro G hG hle
    have h1 := OEvalnQ_right_some O G hG (Nat.pair va vb) hle
    simpa [Nat.unpair_pair] using h1
  show OEvalnQ O (F' + 20) (.comp
    (.prec .right (.comp .succ .zero))
    (.pair (.pair .left .right) .left)) (Nat.pair va vb) = _
  rcases (show va = 0 ∨ va = 1 by omega) with rfl | rfl
  · have hA01 : Nat.pair 0 vb ≤ 1 := by
      interval_cases vb <;> decide
    have hgu : Nat.pair (Nat.pair 0 vb) 0 ≤ 3 :=
      pair_le_three _ _ hA01 (by omega)
    have hprec : OEvalnQ O (F' + 20)
        (.prec .right (.comp .succ .zero))
        (Nat.pair (Nat.pair 0 vb) 0) = some (vb, 0) := by
      have hg : Nat.pair (Nat.pair 0 vb) 0 ≤ F' + 19 := by
        have h1 : Nat.pair 0 vb ≤ 1 := by
          interval_cases vb <;> decide
        have h2 := pair_le_three (Nat.pair 0 vb) 0 h1 (by omega)
        omega
      exact OEvalnQ_prec_zero_some O (F' + 19) _ _ _ _ _ hg
        (hcfA (F' + 20) (by omega) (by omega))
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair hprec]
    simp
  · have hA3 : Nat.pair 1 vb ≤ 3 := pair_le_three 1 vb (by omega) hvb
    have hg1 : Nat.pair (Nat.pair 1 vb) 1 ≤ F' + 19 := by
      have h2 := pair_le_fifteen (Nat.pair 1 vb) 1 hA3 (by omega)
      omega
    have hprec : OEvalnQ O (F' + 20)
        (.prec .right (.comp .succ .zero))
        (Nat.pair (Nat.pair 1 vb) 1) = some (1, 0) := by
      have hg0 : Nat.pair (Nat.pair 1 vb) 0 ≤ F' + 18 := by
        have h2 := pair_le_fifteen (Nat.pair 1 vb) 0 hA3 (by omega)
        omega
      have hcf : OEvalnQ O (F' + 20) (.right : OCode) (Nat.pair 1 vb)
          = some (vb, 0) :=
        hcfA (F' + 20) (by omega) (by omega)
      have hprec0 : OEvalnQ O (F' + 19)
          (.prec .right (.comp .succ .zero))
          (Nat.pair (Nat.pair 1 vb) 0) = some (vb, 0) :=
        OEvalnQ_prec_zero_some O (F' + 18) _ _ _ _ _ hg0
          (hcfA (F' + 19) (by omega) (by omega))
      have hcg : OEvalnQ O (F' + 20) (.comp .succ .zero)
          (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 vb)) = some (1, 0) := by
        have h1 := OEvalnQ_comp_some O (F' + 20) (by omega) .succ .zero
          (Nat.pair (Nat.pair 1 vb) (Nat.pair 0 vb)) 0 1 0 0
          (by
            have h2 := pair_le_fifteen (Nat.pair 1 vb) (Nat.pair 0 vb) hA3
              (pair_le_three 0 vb (by omega) hvb)
            omega)
          (by omega)
          (OEvalnQ_zero_some O _ (by omega) _ (by
            have h2 := pair_le_fifteen (Nat.pair 1 vb) (Nat.pair 0 vb) hA3
              (pair_le_three 0 vb (by omega) hvb)
            omega))
          (OEvalnQ_succ_some O _ (by omega) _ (by omega))
        simpa using h1
      have hfin := OEvalnQ_prec_one_some O (F' + 18) _ _ (Nat.pair 1 vb)
        vb 0 vb 0 1 0 hg1 hcf hprec0 hcg
      simpa using hfin
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair hprec]
    have hval : 1 + vb - 1 * vb = 1 := by omega
    simp [hval]

/-- OCode program for a circuit at baked assignment code `acode`,
on input `0`, returning the value; oracle gates compile to
`.query` nodes. The `iteC` arm is eager (see section header). -/
def prog (acode : Nat) : Circ → OCode
  | .constF => .zero
  | .constT => constNat 1
  | .input i => constNat (bitOf acode i)
  | .oracleLeaf k => .comp .query (constNat k)
  | .notC c => .comp notProg (prog acode c)
  | .andC x y => .comp andProg (.pair (prog acode x) (prog acode y))
  | .orC x y => .comp orProg (.pair (prog acode x) (prog acode y))
  | .oracleOf c => .comp .query (prog acode c)
  | .iteC cond x y =>
    .comp iteProg (.pair (.pair (prog acode x) (prog acode y))
      (prog acode cond))
/-- Route (a) grounding at sufficient fuel, ite-free oracle fragment:
`prog` preserves value and query count of `evalC` (index-oracle
grade; Alg-oracle grade via `fun n => OAlg (p.1, Nat.pair p.2 n)`). -/
theorem prog_correct_iteFree : ∀ (c : Circ), iteFree c = true →
    ∀ (O : Nat → Bool) (acode : Nat), ∃ F : Nat,
      OEvalnQ O F (prog acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1) := by
  intro c
  induction c with
  | constF =>
    intro _ O acode
    exact ⟨1, by simp [prog, OEvalnQ, evalC]⟩
  | constT =>
    intro _ O acode
    refine ⟨2, ?_⟩
    simp only [prog, evalC]
    rw [constNat_eval 1 2 O (by norm_num)]
    try simp [OEvalnQ]
  | input i =>
    intro _ O acode
    refine ⟨bitOf acode i + 1, ?_⟩
    simp only [prog, evalC, assign]
    rw [constNat_eval (bitOf acode i) (bitOf acode i + 1) O (by omega),
      bitOf_eq]
    rfl
  | oracleLeaf k =>
    intro _ O acode
    refine ⟨k + 1, ?_⟩
    show OEvalnQ O (k + 1) (.comp .query (constNat k)) 0 = _
    rw [OEvalnQ_comp_some O (k + 1) (by omega) .query (constNat k) 0 k _ 0 1
      (by omega) (by omega) (constNat_eval k (k + 1) O (by omega))
      (OEvalnQ_query_some O (k + 1) (by omega) k (by omega))]
    simp only [evalC]
    by_cases hk : O k <;> simp [hk]
  | notC c ih =>
    intro h O acode
    simp only [iteFree] at h
    obtain ⟨F₁, hF₁⟩ := ih h O acode
    refine ⟨max F₁ 3, ?_⟩
    have hmono := OEvalnQ_mono F₁ (max F₁ 3) (Nat.le_max_left F₁ 3) _ 0 O _
      hF₁
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have hmax3 : 3 ≤ max F₁ 3 := Nat.le_max_right _ _
    show OEvalnQ O (max F₁ 3) (.comp notProg (prog acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (notProg_eval O _ _ hvle (Nat.le_max_right _ _))]
    simp only [evalC_notC]
    by_cases hv : (evalC O (assign acode) c).1 <;> simp [hv]
  | andC x y ihx ihy =>
    intro h O acode
    simp only [iteFree, Bool.and_eq_true] at h
    obtain ⟨F₁, hF₁⟩ := ihx h.1 O acode
    obtain ⟨F₂, hF₂⟩ := ihy h.2 O acode
    refine ⟨max (max F₁ F₂) 20, ?_⟩
    have hm1 := OEvalnQ_mono F₁ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₁
    have hm2 := OEvalnQ_mono F₂ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₂
    have hvx : (if (evalC O (assign acode) x).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) x).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 3 := by
      have hlt := Nat.pair_lt_max_add_one_sq
        (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0)
      have hM : max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by omega
      have hsq : (max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) + 1) ^ 2 ≤ 4 :=
        Nat.pow_le_pow_left (show max (if (evalC O (assign acode) x).1 then 1 else 0) (if (evalC O (assign acode) y).1 then 1 else 0) + 1 ≤ 2 by omega) 2
      omega
    have hmax10 : 20 ≤ max (max F₁ F₂) 20 := Nat.le_max_right _ _
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O _ (.comp andProg (.pair (prog acode x) (prog acode y))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (andProg_eval O (max (max F₁ F₂) 20) _ _ hvx hvy (by omega))]
    simp only [evalC_andC]
    by_cases hx : (evalC O (assign acode) x).1 <;>
      by_cases hy : (evalC O (assign acode) y).1 <;> simp [hx, hy]
  | orC x y ihx ihy =>
    intro h O acode
    simp only [iteFree, Bool.and_eq_true] at h
    obtain ⟨F₁, hF₁⟩ := ihx h.1 O acode
    obtain ⟨F₂, hF₂⟩ := ihy h.2 O acode
    refine ⟨max (max F₁ F₂) 20, ?_⟩
    have hm1 := OEvalnQ_mono F₁ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₁
    have hm2 := OEvalnQ_mono F₂ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₂
    have hvx : (if (evalC O (assign acode) x).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) x).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 3 := by
      have hlt := Nat.pair_lt_max_add_one_sq
        (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0)
      have hM : max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by omega
      have hsq : (max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) + 1) ^ 2 ≤ 4 :=
        Nat.pow_le_pow_left (show max (if (evalC O (assign acode) x).1 then 1 else 0) (if (evalC O (assign acode) y).1 then 1 else 0) + 1 ≤ 2 by omega) 2
      omega
    have hmax10 : 20 ≤ max (max F₁ F₂) 20 := Nat.le_max_right _ _
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O _ (.comp orProg (.pair (prog acode x) (prog acode y))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (orProg_eval O (max (max F₁ F₂) 20) _ _ hvx hvy (by omega))]
    simp only [evalC_orC]
    by_cases hx : (evalC O (assign acode) x).1 <;>
      by_cases hy : (evalC O (assign acode) y).1 <;> simp [hx, hy]
  | oracleOf c ih =>
    intro h O acode
    simp only [iteFree] at h
    obtain ⟨F₁, hF₁⟩ := ih h O acode
    refine ⟨max F₁ 2, ?_⟩
    have hmono := OEvalnQ_mono F₁ _ (Nat.le_max_left F₁ 2) _ 0 O _ hF₁
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have hmax2 : 2 ≤ max F₁ 2 := Nat.le_max_right _ _
    show OEvalnQ O _ (.comp .query (prog acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (OEvalnQ_query_some O _ (by omega) _ (by omega))]
    simp only [evalC_oracleOf]
    by_cases hc : (evalC O (assign acode) c).1 <;> simp [hc]
  | iteC cond x y _ _ _ =>
    intro h
    simp [iteFree] at h

/-- tmCost corollary of route (a): at some fuel `F`, `tmCost` of the
program is `(F, evalC queries)`. -/
theorem prog_tmCost_iteFree {c : Circ} (hc : iteFree c = true)
    (O : Nat → Bool) (acode : Nat) :
    ∃ F : Nat, tmCost O F (prog acode c) 0
      = (F, (evalC O (assign acode) c).2.1) := by
  obtain ⟨F, hF⟩ := prog_correct_iteFree c hc O acode
  exact ⟨F, by unfold tmCost; rw [hF]⟩

/-! ### progL lazy coding + leak characterization
(BridgeTransferShadow CircApp loop_05 replay of bridgecoding_03/04):
progL, lazyQ, progL_correct, iteElseFree,
progL_tmCost_exact, leakCirc facts, Nat on-image reverse,
leakQ, lazyQ_eq_evalC_add_leak, leakZeroAt,
progL_exact_iff_leakZeroAt. Excluded sister-side: prog-coding
B0 refutations (encodeProg section) and encodeProg on-image. -/

theorem pair_le_three_of_le_one : ∀ a b : Nat, a ≤ 1 → b ≤ 1 →
    Nat.pair a b ≤ 3 := by
  intro a b ha hb
  have hlt := Nat.pair_lt_max_add_one_sq a b
  have hM : max a b ≤ 1 := by omega
  have hsq : (max a b + 1) ^ 2 ≤ 4 :=
    Nat.pow_le_pow_left (show max a b + 1 ≤ 2 by omega) 2
  omega

/-- Prec-conditional lazy coding (see section header): mirrors
`prog` except the `iteC` arm. -/
def progL (acode : Nat) : Circ → OCode
  | .constF => .zero
  | .constT => constNat 1
  | .input i => constNat (bitOf acode i)
  | .oracleLeaf k => .comp .query (constNat k)
  | .notC c => .comp notProg (progL acode c)
  | .andC x y => .comp andProg (.pair (progL acode x) (progL acode y))
  | .orC x y => .comp orProg (.pair (progL acode x) (progL acode y))
  | .oracleOf c => .comp .query (progL acode c)
  | .iteC cond x y =>
    .comp (.prec (progL acode y) (.comp (progL acode x) .zero))
      (.pair .zero (progL acode cond))

/-- Query count of `progL` programs (leak formula): at `iteC`, the
else-branch count is paid once on the else path and twice on the
then path (prec base + recursion base). -/
def lazyQ (O a : Nat → Bool) : Circ → Nat
  | .constF => 0
  | .constT => 0
  | .input _ => 0
  | .oracleLeaf _ => 1
  | .notC c => lazyQ O a c
  | .andC x y => lazyQ O a x + lazyQ O a y
  | .orC x y => lazyQ O a x + lazyQ O a y
  | .oracleOf c => lazyQ O a c + 1
  | .iteC cond x y =>
    lazyQ O a cond
      + (if (evalC O a cond).1
        then 2 * lazyQ O a y + lazyQ O a x
        else lazyQ O a y)

/-- `progL` correctness at sufficient fuel, all circuits: value is
`evalC`'s, query count is `lazyQ` (exact iff else-branch is
query-free on then-path oracles; see `lazyQ_eq_of_iteElseFree`). -/
theorem progL_correct : ∀ (c : Circ) (O : Nat → Bool) (acode : Nat),
    ∃ F : Nat,
      OEvalnQ O F (progL acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          lazyQ O (assign acode) c) := by
  intro c
  induction c with
  | constF =>
    intro O acode
    exact ⟨1, by simp [progL, OEvalnQ, evalC, lazyQ]⟩
  | constT =>
    intro O acode
    refine ⟨2, ?_⟩
    simp only [progL, evalC, lazyQ]
    rw [constNat_eval 1 2 O (by norm_num)]
    try simp [OEvalnQ]
  | input i =>
    intro O acode
    refine ⟨bitOf acode i + 1, ?_⟩
    simp only [progL, evalC, assign, lazyQ]
    rw [constNat_eval (bitOf acode i) (bitOf acode i + 1) O (by omega),
      bitOf_eq]
    rfl
  | oracleLeaf k =>
    intro O acode
    refine ⟨k + 1, ?_⟩
    show OEvalnQ O (k + 1) (.comp .query (constNat k)) 0 = _
    rw [OEvalnQ_comp_some O (k + 1) (by omega) .query (constNat k) 0 k _ 0 1
      (by omega) (by omega) (constNat_eval k (k + 1) O (by omega))
      (OEvalnQ_query_some O (k + 1) (by omega) k (by omega))]
    simp only [lazyQ, evalC]
    by_cases hk : O k <;> simp [hk]
  | notC c ih =>
    intro O acode
    obtain ⟨F₁, hF₁⟩ := ih O acode
    refine ⟨max F₁ 3, ?_⟩
    have hmono := OEvalnQ_mono F₁ (max F₁ 3) (Nat.le_max_left F₁ 3) _ 0 O _
      hF₁
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have hmax3 : 3 ≤ max F₁ 3 := Nat.le_max_right _ _
    show OEvalnQ O (max F₁ 3) (.comp notProg (progL acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (notProg_eval O _ _ hvle (Nat.le_max_right _ _))]
    simp only [lazyQ, evalC_notC]
    by_cases hv : (evalC O (assign acode) c).1 <;> simp [hv]
  | andC x y ihx ihy =>
    intro O acode
    obtain ⟨F₁, hF₁⟩ := ihx O acode
    obtain ⟨F₂, hF₂⟩ := ihy O acode
    refine ⟨max (max F₁ F₂) 20, ?_⟩
    have hm1 := OEvalnQ_mono F₁ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₁
    have hm2 := OEvalnQ_mono F₂ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₂
    have hvx : (if (evalC O (assign acode) x).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) x).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 3 := by
      have hlt := Nat.pair_lt_max_add_one_sq
        (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0)
      have hM : max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by omega
      have hsq : (max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) + 1) ^ 2 ≤ 4 :=
        Nat.pow_le_pow_left (show max (if (evalC O (assign acode) x).1 then 1 else 0) (if (evalC O (assign acode) y).1 then 1 else 0) + 1 ≤ 2 by omega) 2
      omega
    have hmax20 : 20 ≤ max (max F₁ F₂) 20 := Nat.le_max_right _ _
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O _ (.comp andProg (.pair (progL acode x) (progL acode y))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (andProg_eval O (max (max F₁ F₂) 20) _ _ hvx hvy (by omega))]
    simp only [lazyQ, evalC_andC]
    by_cases hx : (evalC O (assign acode) x).1 <;>
      by_cases hy : (evalC O (assign acode) y).1 <;> simp [hx, hy]
  | orC x y ihx ihy =>
    intro O acode
    obtain ⟨F₁, hF₁⟩ := ihx O acode
    obtain ⟨F₂, hF₂⟩ := ihy O acode
    refine ⟨max (max F₁ F₂) 20, ?_⟩
    have hm1 := OEvalnQ_mono F₁ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₁
    have hm2 := OEvalnQ_mono F₂ (max (max F₁ F₂) 20) (by omega) _ 0 O _ hF₂
    have hvx : (if (evalC O (assign acode) x).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) x).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 3 := by
      have hlt := Nat.pair_lt_max_add_one_sq
        (if (evalC O (assign acode) x).1 then 1 else 0)
        (if (evalC O (assign acode) y).1 then 1 else 0)
      have hM : max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by omega
      have hsq : (max (if (evalC O (assign acode) x).1 then 1 else 0)
          (if (evalC O (assign acode) y).1 then 1 else 0) + 1) ^ 2 ≤ 4 :=
        Nat.pow_le_pow_left (show max (if (evalC O (assign acode) x).1 then 1 else 0) (if (evalC O (assign acode) y).1 then 1 else 0) + 1 ≤ 2 by omega) 2
      omega
    have hmax20 : 20 ≤ max (max F₁ F₂) 20 := Nat.le_max_right _ _
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O _ (.comp orProg (.pair (progL acode x) (progL acode y))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (orProg_eval O (max (max F₁ F₂) 20) _ _ hvx hvy (by omega))]
    simp only [lazyQ, evalC_orC]
    by_cases hx : (evalC O (assign acode) x).1 <;>
      by_cases hy : (evalC O (assign acode) y).1 <;> simp [hx, hy]
  | oracleOf c ih =>
    intro O acode
    obtain ⟨F₁, hF₁⟩ := ih O acode
    refine ⟨max F₁ 2, ?_⟩
    have hmono := OEvalnQ_mono F₁ _ (Nat.le_max_left F₁ 2) _ 0 O _ hF₁
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have hmax2 : 2 ≤ max F₁ 2 := Nat.le_max_right _ _
    show OEvalnQ O _ (.comp .query (progL acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (OEvalnQ_query_some O _ (by omega) _ (by omega))]
    simp only [lazyQ, evalC_oracleOf]
    by_cases hc : (evalC O (assign acode) c).1 <;> simp [hc]
  | iteC cond x y ihc ihx ihy =>
    intro O acode
    obtain ⟨Fc, hFc⟩ := ihc O acode
    obtain ⟨Fx, hFx⟩ := ihx O acode
    obtain ⟨Fy, hFy⟩ := ihy O acode
    refine ⟨max (max Fc Fx) Fy + 4, ?_⟩
    have hmonoC := OEvalnQ_mono Fc (max (max Fc Fx) Fy + 4) (by omega) _ 0 O _ hFc
    have hmonoX := OEvalnQ_mono Fx (max (max Fc Fx) Fy + 4) (by omega) _ 0 O _ hFx
    have hmonoY := OEvalnQ_mono Fy (max (max Fc Fx) Fy + 4) (by omega) _ 0 O _ hFy
    have hmonoY' := OEvalnQ_mono Fy (max (max Fc Fx) Fy + 3) (by omega) _ 0 O _
      hFy
    have hvc : (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) cond).1 <;> simp
    have hvy : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) y).1 <;> simp
    have hpair0 : Nat.pair 0
        (if (evalC O (assign acode) cond).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) cond).1 <;> decide
    have hpair : OEvalnQ O (max (max Fc Fx) Fy + 4)
        (.pair .zero (progL acode cond)) 0
        = some (Nat.pair 0
            (if (evalC O (assign acode) cond).1 then 1 else 0),
          0 + lazyQ O (assign acode) cond) :=
      OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
        (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hmonoC
    show OEvalnQ O _ (.comp
      (.prec (progL acode y) (.comp (progL acode x) .zero))
      (.pair .zero (progL acode cond))) 0 = _
    by_cases hc : (evalC O (assign acode) cond).1
    · have hvc1 : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 1 := by simp [hc]
      rw [hvc1] at hpair
      have hprec : OEvalnQ O (max (max Fc Fx) Fy + 4)
          (.prec (progL acode y) (.comp (progL acode x) .zero))
          (Nat.pair 0 1)
          = some ((if (evalC O (assign acode) x).1 then 1 else 0),
            lazyQ O (assign acode) y + lazyQ O (assign acode) y
              + lazyQ O (assign acode) x) := by
        have hprec0 : OEvalnQ O (max (max Fc Fx) Fy + 3)
            (.prec (progL acode y) (.comp (progL acode x) .zero))
            (Nat.pair 0 0)
            = some ((if (evalC O (assign acode) y).1 then 1 else 0),
              lazyQ O (assign acode) y) :=
          OEvalnQ_prec_zero_some O (max (max Fc Fx) Fy + 2) _ _ _ _ _
            (by have e : Nat.pair 0 0 = 0 := rfl; omega) hmonoY'
        have hcg : OEvalnQ O (max (max Fc Fx) Fy + 4)
            (.comp (progL acode x) .zero)
            (Nat.pair 0 (Nat.pair 0
              (if (evalC O (assign acode) y).1 then 1 else 0)))
            = some ((if (evalC O (assign acode) x).1 then 1 else 0),
              lazyQ O (assign acode) x) := by
          have hle1 : Nat.pair 0
              (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
            cases (evalC O (assign acode) y).1 <;> decide
          have hle2 := pair_le_three_of_le_one 0
            (Nat.pair 0 (if (evalC O (assign acode) y).1 then 1 else 0))
            (by omega) hle1
          have hd : Nat.pair 0 (Nat.pair 0
              (if (evalC O (assign acode) y).1 then 1 else 0)) ≤ 1 := by
            cases h : (evalC O (assign acode) y).1 <;> decide
          have h1 := OEvalnQ_comp_some O (max (max Fc Fx) Fy + 4) (by omega) (progL acode x) .zero
            (Nat.pair 0 (Nat.pair 0 (if (evalC O (assign acode) y).1 then 1 else 0))) 0 _ _ _
            (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega) (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega)
            (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hmonoX
          simpa using h1
        have hfin := OEvalnQ_prec_one_some O (max (max Fc Fx) Fy + 2) _ _ 0
          (if (evalC O (assign acode) y).1 then 1 else 0)
          (lazyQ O (assign acode) y)
          (if (evalC O (assign acode) y).1 then 1 else 0)
          (lazyQ O (assign acode) y)
          (if (evalC O (assign acode) x).1 then 1 else 0)
          (lazyQ O (assign acode) x)
          (by have e : Nat.pair 0 1 = 1 := rfl; omega) hmonoY hprec0 hcg
        simpa using hfin
      rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega) (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega)
        hpair hprec]
      simp [lazyQ, evalC_iteC, hc, two_mul]
    · have hvc0 : (if (evalC O (assign acode) cond).1 then 1 else 0)
          = 0 := by simp [hc]
      rw [hvc0] at hpair
      have hprec : OEvalnQ O (max (max Fc Fx) Fy + 4)
          (.prec (progL acode y) (.comp (progL acode x) .zero))
          (Nat.pair 0 0)
          = some ((if (evalC O (assign acode) y).1 then 1 else 0),
            lazyQ O (assign acode) y) :=
        OEvalnQ_prec_zero_some O (max (max Fc Fx) Fy + 3) _ _ _ _ _
          (by have e : Nat.pair 0 0 = 0 := rfl; omega) hmonoY
      rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega) (by have h01 : Nat.pair 0 1 = 1 := rfl; have h00 : Nat.pair 0 0 = 0 := rfl; omega)
        hpair hprec]
      simp [lazyQ, evalC_iteC, hc]

/-- Else-oracle-free fragment predicate: every `iteC` else-branch is
oracle-free (loop_01 predicate), recursively. -/
def iteElseFree : Circ → Bool
  | .constF => true
  | .constT => true
  | .input _ => true
  | .oracleLeaf _ => true
  | .oracleOf c => iteElseFree c
  | .notC c => iteElseFree c
  | .andC x y => iteElseFree x && iteElseFree y
  | .orC x y => iteElseFree x && iteElseFree y
  | .iteC cond x y =>
    iteElseFree cond && iteElseFree x && iteElseFree y && oracleFree y

/-- On the else-oracle-free fragment, `lazyQ` equals the lazy evalC
query count (the prec leak term vanishes: else-branch queries 0). -/
theorem lazyQ_eq_of_iteElseFree : ∀ (c : Circ), iteElseFree c = true →
    ∀ (O a : Nat → Bool), lazyQ O a c = (evalC O a c).2.1 := by
  intro c
  induction c with
  | constF => intro _ O a; rfl
  | constT => intro _ O a; rfl
  | input i => intro _ O a; rfl
  | oracleLeaf k => intro _ O a; rfl
  | notC c ih =>
    intro h O a
    simp only [iteElseFree] at h
    simp [lazyQ, evalC_notC, ih h]
  | andC x y ihx ihy =>
    intro h O a
    simp only [iteElseFree, Bool.and_eq_true] at h
    simp [lazyQ, evalC_andC, ihx h.1, ihy h.2]
  | orC x y ihx ihy =>
    intro h O a
    simp only [iteElseFree, Bool.and_eq_true] at h
    simp [lazyQ, evalC_orC, ihx h.1, ihy h.2]
  | oracleOf c ih =>
    intro h O a
    simp only [iteElseFree] at h
    simp [lazyQ, evalC_oracleOf, ih h]
  | iteC cond x y ihc ihx ihy =>
    intro h O a
    simp only [iteElseFree, Bool.and_eq_true] at h
    have hqy : lazyQ O a y = 0 := by
      rw [ihy h.1.2]
      exact queries_eq_zero_of_oracleFree y h.2 O a
    have hqy' : (evalC O a y).2.1 = 0 := by
      rw [← ihy h.1.2 O a]
      exact hqy
    simp only [lazyQ, evalC_iteC]
    by_cases hc : (evalC O a cond).1 <;>
      simp [hc, ihc h.1.1.1, ihx h.1.1.2, hqy, hqy']

/-- GROUNDED (Task 1): on the else-oracle-free fragment, `progL`
preserves evalC value and lazy query count at sufficient fuel. -/
theorem progL_tmCost_exact {c : Circ} (hc : iteElseFree c = true)
    (O : Nat → Bool) (acode : Nat) :
    ∃ F : Nat, tmCost O F (progL acode c) 0
        = (F, (evalC O (assign acode) c).2.1)
      ∧ OEvalnQ O F (progL acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1) := by
  obtain ⟨F, hF⟩ := progL_correct c O acode
  rw [lazyQ_eq_of_iteElseFree c hc O (assign acode)] at hF
  exact ⟨F, by unfold tmCost; rw [hF], hF⟩

/-- Leak witness circuit for the prec coding route. -/
def leakCirc : Circ := .iteC (.oracleLeaf 0) (.oracleLeaf 1) (.oracleLeaf 2)

theorem leakCirc_lazyQ : lazyQ (fun _ => true) (assign 0) leakCirc = 4 := by
  decide

theorem leakCirc_evalC_queries :
    (evalC (fun _ => true) (assign 0) leakCirc).2.1 = 2 := by
  decide

/-- The prec coding `progL` is not lazy-exact at `leakCirc` under
the true oracle: its tmCost second component is 4, evalC's is 2
(the progL-specific leak; no general-coding impossibility is
claimed, see section header). -/
theorem progL_leak_at_leakCirc :
    ∃ F : Nat, tmCost (fun _ => true) F (progL 0 leakCirc) 0 = (F, 4) := by
  obtain ⟨F, hF⟩ := progL_correct leakCirc (fun _ => true) 0
  rw [leakCirc_lazyQ] at hF
  exact ⟨F, by unfold tmCost; rw [hF]⟩

/-- Positive on-image form for the loop_01 Nat coding: the reverse
equation holds exactly on the range of `encode`. -/
theorem encode_decode_on_image : ∀ n : Nat,
    (∃ c : Circ, encode c = n) → encode (decode n) = n := by
  rintro n ⟨c, rfl⟩
  rw [decode_encode]

/-- Explicit leak term: `lazyQ - evalC queries`, recursively. -/
def leakQ (O a : Nat → Bool) : Circ → Nat
  | .constF => 0
  | .constT => 0
  | .input _ => 0
  | .oracleLeaf _ => 0
  | .notC c => leakQ O a c
  | .andC x y => leakQ O a x + leakQ O a y
  | .orC x y => leakQ O a x + leakQ O a y
  | .oracleOf c => leakQ O a c
  | .iteC cond x y =>
    leakQ O a cond
      + (if (evalC O a cond).1
        then leakQ O a x + 2 * lazyQ O a y
        else leakQ O a y)

/-- Characterization: progL query count = lazy evalC count + leak. -/
theorem lazyQ_eq_evalC_add_leak : ∀ (c : Circ) (O a : Nat → Bool),
    lazyQ O a c = (evalC O a c).2.1 + leakQ O a c := by
  intro c
  induction c with
  | constF => intro O a; rfl
  | constT => intro O a; rfl
  | input i => intro O a; rfl
  | oracleLeaf k => intro O a; rfl
  | notC c ih =>
    intro O a
    simp [lazyQ, leakQ, evalC_notC, ih]
  | andC x y ihx ihy =>
    intro O a
    simp only [lazyQ, leakQ, evalC_andC, ihx, ihy]
    omega
  | orC x y ihx ihy =>
    intro O a
    simp only [lazyQ, leakQ, evalC_orC, ihx, ihy]
    omega
  | oracleOf c ih =>
    intro O a
    simp only [lazyQ, leakQ, evalC_oracleOf, ih]
    omega
  | iteC cond x y ihc ihx ihy =>
    intro O a
    by_cases hc : (evalC O a cond).1 <;>
      simp [lazyQ, leakQ, evalC_iteC, hc, ihc, ihx, ihy] <;> omega

/-- Pointwise leak-free condition (recursive, oracle-dependent). -/
def leakZeroAt (O a : Nat → Bool) : Circ → Prop
  | .constF => True
  | .constT => True
  | .input _ => True
  | .oracleLeaf _ => True
  | .notC c => leakZeroAt O a c
  | .andC x y => leakZeroAt O a x ∧ leakZeroAt O a y
  | .orC x y => leakZeroAt O a x ∧ leakZeroAt O a y
  | .oracleOf c => leakZeroAt O a c
  | .iteC cond x y =>
    leakZeroAt O a cond
      ∧ (if (evalC O a cond).1
        then leakZeroAt O a x ∧ lazyQ O a y = 0
        else leakZeroAt O a y)

theorem leakQ_eq_zero_iff : ∀ (c : Circ) (O a : Nat → Bool),
    leakQ O a c = 0 ↔ leakZeroAt O a c := by
  intro c
  induction c with
  | constF => intro O a; simp [leakQ, leakZeroAt]
  | constT => intro O a; simp [leakQ, leakZeroAt]
  | input i => intro O a; simp [leakQ, leakZeroAt]
  | oracleLeaf k => intro O a; simp [leakQ, leakZeroAt]
  | notC c ih =>
    intro O a
    simp [leakQ, leakZeroAt, ih]
  | andC x y ihx ihy =>
    intro O a
    simp [leakQ, leakZeroAt, ihx, ihy, Nat.add_eq_zero]
  | orC x y ihx ihy =>
    intro O a
    simp [leakQ, leakZeroAt, ihx, ihy, Nat.add_eq_zero]
  | oracleOf c ih =>
    intro O a
    simp [leakQ, leakZeroAt, ih]
  | iteC cond x y ihc ihx ihy =>
    intro O a
    by_cases hc : (evalC O a cond).1 <;>
      simp [leakQ, leakZeroAt, hc, ihc, ihx, ihy, Nat.add_eq_zero] <;>
      omega

/-- On the else-oracle-free fragment the leak vanishes everywhere. -/
theorem leakQ_eq_zero_of_iteElseFree (c : Circ)
    (hc : iteElseFree c = true) (O a : Nat → Bool) :
    leakQ O a c = 0 := by
  have h1 := lazyQ_eq_evalC_add_leak c O a
  have h2 := lazyQ_eq_of_iteElseFree c hc O a
  omega

/-- Pointwise characterization of progL lazy-exactness. -/
theorem progL_exact_iff_leakZeroAt (c : Circ) (O : Nat → Bool)
    (acode : Nat) :
    (∃ F : Nat, OEvalnQ O F (progL acode c) 0
        = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1))
      ↔ leakZeroAt O (assign acode) c := by
  constructor
  · rintro ⟨F₂, hF₂⟩
    obtain ⟨F₁, hF₁⟩ := progL_correct c O acode
    have hmono1 := OEvalnQ_mono F₁ (max F₁ F₂) (Nat.le_max_left F₁ F₂) _ 0 O _
      hF₁
    have hmono2 := OEvalnQ_mono F₂ (max F₁ F₂) (Nat.le_max_right F₁ F₂) _ 0 O _
      hF₂
    rw [hmono2] at hmono1
    have hqeq : lazyQ O (assign acode) c
        = (evalC O (assign acode) c).2.1 :=
      (congrArg Prod.snd (Option.some.inj hmono1)).symm
    have hleak : leakQ O (assign acode) c = 0 := by
      have h3 := lazyQ_eq_evalC_add_leak c O (assign acode)
      omega
    exact (leakQ_eq_zero_iff c O (assign acode)).mp hleak
  · intro hz
    have hleak : leakQ O (assign acode) c = 0 :=
      (leakQ_eq_zero_iff c O (assign acode)).mpr hz
    obtain ⟨F, hF⟩ := progL_correct c O acode
    refine ⟨F, ?_⟩
    rw [lazyQ_eq_evalC_add_leak c O (assign acode), hleak, Nat.add_zero] at hF
    exact hF

/-- The structural else-free condition is not necessary: a
constant-false cond never pays the then-branch leak, so leak is
identically zero although the else-branch is queried. -/
theorem leakQ_zero_not_imp_iteElseFree :
    (∀ O a : Nat → Bool,
      leakQ O a (.iteC .constF (.oracleLeaf 0) (.oracleLeaf 1)) = 0)
    ∧ iteElseFree (.iteC .constF (.oracleLeaf 0) (.oracleLeaf 1))
        = false := by
  constructor
  · intro O a
    simp [leakQ, evalC]
  · decide

theorem constNat_head : ∀ k : Nat,
    constNat k = .zero ∨ ∃ cf cg : OCode, constNat k = .comp cf cg := by
  intro k
  cases k with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr ⟨.succ, constNat k, rfl⟩

/-- Head characterization of the prog image. -/
theorem prog_head : ∀ (acode : Nat) (c : Circ),
    prog acode c = .zero ∨ ∃ cf cg : OCode, prog acode c = .comp cf cg := by
  intro acode c
  cases c with
  | constF => exact Or.inl rfl
  | constT => exact constNat_head 1
  | input i => exact constNat_head _
  | oracleLeaf k => exact Or.inr ⟨.query, constNat k, rfl⟩
  | notC c => exact Or.inr ⟨notProg, prog acode c, rfl⟩
  | andC x y => exact Or.inr ⟨andProg, _, rfl⟩
  | orC x y => exact Or.inr ⟨orProg, _, rfl⟩
  | oracleOf c => exact Or.inr ⟨.query, prog acode c, rfl⟩
  | iteC cond x y => exact Or.inr ⟨_, _, rfl⟩

/-! ### Pump code tmCost (BridgeTransferShadow, RichnessShadow
replay): pump_tmCost_any_input at any input below fuel. -/

theorem tmCost_pair_zero (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    tmCost O F (.pair c .zero) x = tmCost O F c x := by
  cases F with
  | zero => simp [tmCost, OEvalnQ]
  | succ k =>
    by_cases hx : x ≤ k
    · cases h : OEvalnQ O (k + 1) c x with
      | none => simp [tmCost, OEvalnQ, hx, h]
      | some r =>
        obtain ⟨y, q⟩ := r
        simp [tmCost, OEvalnQ, hx, h]
    · have hg := tmCost_guard (O := O) (k := k) (c := c) (x := x) (by omega)
      rw [hg]
      simp [tmCost, OEvalnQ, hx]

def padPair : OCode → Nat → OCode
  | c, 0 => c
  | c, k + 1 => .pair (padPair c k) .zero

theorem padPair_tmCost (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    ∀ k, tmCost O F (padPair c k) x = tmCost O F c x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show tmCost O F (.pair (padPair c k) .zero) x = _
    rw [tmCost_pair_zero, ih]

theorem pump_eval_any_input (O : Nat → Bool) :
    ∀ (k q x : Nat), x ≤ k →
      ∃ y, OEvalnQ O (k + 1) (pumpCode q) x = some (y, q) := by
  intro k q
  induction q with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    simp [pumpCode, OEvalnQ, hx]
  | succ q ih =>
    intro x hx
    obtain ⟨y, hy⟩ := ih x hx
    refine ⟨Nat.pair (if O x then 1 else 0) y, ?_⟩
    simp [pumpCode, OEvalnQ, hy, hx]
    omega

theorem pump_tmCost_any_input (O : Nat → Bool) (k q x : Nat) (hx : x ≤ k) :
    tmCost O (k + 1) (pumpCode q) x = (k + 1, q) := by
  obtain ⟨y, hy⟩ := pump_eval_any_input O k q x hx
  simp [tmCost, hy]

theorem padPump_tmCost (O : Nat → Bool) (K q' k x : Nat)
    (hK : 1 ≤ K) (hx : x < K) :
    tmCost O K (padPair (pumpCode q') k) x = (K, q') := by
  rw [padPair_tmCost]
  obtain ⟨k0, hk0⟩ : ∃ k0, K = k0 + 1 := ⟨K - 1, by omega⟩
  rw [hk0]
  exact pump_tmCost_any_input O k0 q' x (by omega)

end CircReplay

namespace FintableReplay

/-! ### Finite-table OCode checker construction
(FiniteTableCheckerShadow lines 71-640: table measure/fuel bounds,
constCode/entryDistCode/minCode/
eEntryCode Partrec codes,
	ableCode/ejTableCode, evaln_rejTableCode,
	mConstructivePoly_of_rejectTable; lines 988-991:
	mConstructivePoly_of_falseSet). -/

def tableMaxEnc : List Cost → Nat
  | [] => 0
  | c :: T => max (Nat.pair c.1 c.2) (tableMaxEnc T)

/-- Table measure: largest encoded entry plus length. -/
def tableMeasure (T : List Cost) : Nat := tableMaxEnc T + T.length

/-- Master value bound at input size `s` for table `T`: dominates
the encoded input `Nat.pair a b`, every encoded entry, every entry
distance, and (through the length summand in the measure) every
reject-fold partial sum. -/
def tableU (T : List Cost) (s : Nat) : Nat :=
  2 * (s + tableMeasure T + 2) ^ 2 + s + tableMeasure T + 10

/-- The S33 nested-pair bound at parameter `M` (`pair_nested_le`). -/
def fuelBoundNat (M : Nat) : Nat := (4 * (M + 2) ^ 2 + 3) ^ 2 + M + 2

theorem fuelBoundNat_ge (M : Nat) : M ≤ fuelBoundNat M := by
  unfold fuelBoundNat
  omega

theorem fuelBoundNat_mono {M M' : Nat} (h : M ≤ M') :
    fuelBoundNat M ≤ fuelBoundNat M' := by
  unfold fuelBoundNat
  have hsq : (M + 2) ^ 2 ≤ (M' + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq2 : (4 * (M + 2) ^ 2 + 3) ^ 2 ≤ (4 * (M' + 2) ^ 2 + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

/-- Nested-pair obligation form: components and slack all
`≤ M + 2` imply the pair expression is `≤ fuelBoundNat M`. -/
theorem pair3_le {M x y z t : Nat}
    (hx : x ≤ M + 2) (hy : y ≤ M + 2) (hz : z ≤ M + 2) (ht : t ≤ M + 2) :
    Nat.pair x (Nat.pair y z) + t ≤ fuelBoundNat M := by
  simpa [fuelBoundNat] using pair_nested_le hx hy hz ht

/-- Flat-pair obligation form, reduced to `pair3_le` at `z = 0, t = 0`. -/
theorem pair2_le {M x y : Nat} (hx : x ≤ M + 2) (hy : y ≤ M + 2) :
    Nat.pair x y ≤ fuelBoundNat M := by
  have hmono : Nat.pair x y ≤ Nat.pair x (Nat.pair y 0) :=
    pair_le_pair' le_rfl (Nat.left_le_pair y 0)
  have h3 := pair3_le hx hy (Nat.zero_le _) (Nat.zero_le _)
  omega

theorem tableMaxEnc_cons_ge (c : Cost) (T : List Cost) :
    tableMaxEnc T ≤ tableMaxEnc (c :: T) := by
  simp [tableMaxEnc]

theorem enc_le_tableMeasure {c : Cost} {T : List Cost} (hc : c ∈ T) :
    Nat.pair c.1 c.2 ≤ tableMeasure T := by
  induction T with
  | nil => simp at hc
  | cons d T ih =>
    rw [List.mem_cons] at hc
    unfold tableMeasure tableMaxEnc
    simp only [List.length_cons]
    rcases hc with rfl | hc
    · have h := le_max_left (Nat.pair c.1 c.2) (tableMaxEnc T)
      omega
    · have hih := ih hc
      unfold tableMeasure at hih
      have h := le_max_right (Nat.pair d.1 d.2) (tableMaxEnc T)
      omega

theorem tableMeasure_cons_mono (c : Cost) (T : List Cost) :
    tableMeasure T ≤ tableMeasure (c :: T) := by
  have h := tableMaxEnc_cons_ge c T
  unfold tableMeasure
  simp only [List.length_cons]
  omega

theorem tableU_mono_measure {C C' s : Nat} (h : C ≤ C') :
    2 * (s + C + 2) ^ 2 + s + C + 10 ≤ 2 * (s + C' + 2) ^ 2 + s + C' + 10 := by
  have hsq : (s + C + 2) ^ 2 ≤ (s + C' + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega

theorem tableU_cons_mono (c : Cost) (T : List Cost) (s : Nat) :
    tableU T s ≤ tableU (c :: T) s :=
  tableU_mono_measure (tableMeasure_cons_mono c T)

/-- The encoded input is dominated by `tableU` at its own size. -/
theorem pair_le_tableU (T : List Cost) (a b : Nat) :
    Nat.pair a b ≤ tableU T (a + b) := by
  have h1 : Nat.pair a b < (max a b + 1) ^ 2 := Nat.pair_lt_max_add_one_sq a b
  have hmax : max a b ≤ a + b :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsq : (max a b + 1) ^ 2 ≤ (a + b + tableMeasure T + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  unfold tableU
  omega

/-- Every encoded entry is dominated by `tableU`. -/
theorem enc_le_tableU {c : Cost} {T : List Cost} (hc : c ∈ T) (s : Nat) :
    Nat.pair c.1 c.2 ≤ tableU T s := by
  have h := enc_le_tableMeasure hc
  unfold tableU
  omega

/-! ## Component codes: constants, pair-identity, entry distance,
min, and the single-entry reject test -/

/-- Constant code: `n ↦ n` ignoring the input, by `n` succ steps
on top of zero. -/
def constCode : Nat → Nat.Partrec.Code
  | 0 => .zero
  | n + 1 => .comp .succ (constCode n)

theorem evaln_constCode {n inp k : Nat} (hinp : inp ≤ k) (hn : n ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) (constCode n) inp = some n := by
  induction n generalizing inp with
  | zero => exact evaln_zero_of hinp
  | succ n ih =>
    exact evaln_comp_of hinp (ih hinp (by omega)) (evaln_succ_of (by omega))

/-- Identity on inputs known to be pairs: `pair a b ↦ pair a b`. -/
def idPairCode : Nat.Partrec.Code := .pair .left .right

theorem evaln_idPairCode {k a b : Nat} (h : Nat.pair a b ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) idPairCode (Nat.pair a b)
      = some (Nat.pair a b) := by
  have hl : Nat.Partrec.Code.evaln (k + 1) Nat.Partrec.Code.left (Nat.pair a b)
      = some a := by
    have hh := evaln_left_of h
    rwa [Nat.unpair_pair] at hh
  have hr : Nat.Partrec.Code.evaln (k + 1) Nat.Partrec.Code.right (Nat.pair a b)
      = some b := by
    have hh := evaln_right_of h
    rwa [Nat.unpair_pair] at hh
  exact evaln_pair_of h hl hr

/-- Entry distance test: on encoded input `N = pair a b`, returns
`(N - n0) + (n0 - N)` for the encoded entry `n0`; zero iff `N = n0`.
Uniform in the entry via the S33 `eqCode`. -/
def entryDistCode (n0 : Nat) : Nat.Partrec.Code :=
  .comp eqCode (.pair idPairCode (constCode n0))

theorem evaln_entryDistCode {U k a b n0 : Nat}
    (hk : fuelBoundNat (4 * U + 4) ≤ k)
    (hN : Nat.pair a b ≤ U) (hn0 : n0 ≤ U) :
    Nat.Partrec.Code.evaln (k + 1) (entryDistCode n0) (Nat.pair a b)
      = some ((Nat.pair a b - n0) + (n0 - Nat.pair a b)) := by
  have hNk : Nat.pair a b ≤ k := by
    have hge := fuelBoundNat_ge (4 * U + 4)
    omega
  have hn0k : n0 ≤ k := by
    have hge := fuelBoundNat_ge (4 * U + 4)
    omega
  have hpairc : Nat.Partrec.Code.evaln (k + 1)
      (.pair idPairCode (constCode n0)) (Nat.pair a b)
      = some (Nat.pair (Nat.pair a b) n0) :=
    evaln_pair_of hNk (evaln_idPairCode hNk) (evaln_constCode hNk hn0k)
  have heq : Nat.Partrec.Code.evaln (k + 1) eqCode
      (Nat.pair (Nat.pair a b) n0)
      = some ((Nat.pair a b - n0) + (n0 - Nat.pair a b)) := by
    apply evaln_eqCode
    · have h3 := pair2_le (M := 4 * U + 4) (x := Nat.pair a b) (y := n0)
        (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := Nat.pair a b) (y := n0 + 1)
        (z := Nat.pair a b) (t := n0 + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := Nat.pair a b + 1)
        (y := Nat.pair a b + 1) (z := Nat.pair a b + 1)
        (t := (Nat.pair a b + 1) + n0) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := n0) (y := Nat.pair a b + 1)
        (z := n0) (t := Nat.pair a b + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := n0 + 1) (y := n0 + 1)
        (z := n0 + 1) (t := (n0 + 1) + Nat.pair a b)
        (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := Nat.pair a b - n0)
        (y := n0 - Nat.pair a b)
        (z := (Nat.pair a b - n0) + (n0 - Nat.pair a b)) (t := 0)
        (by omega) (by omega) (by omega) (by omega)
      omega
  exact evaln_comp_of hNk hpairc heq

/-- Minimum of a pair: `pair e r ↦ e - (e - r)`, from S33 `subCode`
applied twice, with the pair-identity in between. -/
def minCode : Nat.Partrec.Code :=
  .comp subCode (.pair .left (.comp subCode idPairCode))

theorem evaln_minCode {U k e r : Nat}
    (hk : fuelBoundNat (4 * U + 4) ≤ k)
    (he : e ≤ 2 * U) (hr : r ≤ 2 * U) :
    Nat.Partrec.Code.evaln (k + 1) minCode (Nat.pair e r)
      = some (e - (e - r)) := by
  have hpairk : Nat.pair e r ≤ k := by
    have h2 := pair2_le (M := 4 * U + 4) (x := e) (y := r) (by omega) (by omega)
    omega
  have hid : Nat.Partrec.Code.evaln (k + 1) idPairCode (Nat.pair e r)
      = some (Nat.pair e r) := evaln_idPairCode hpairk
  have hsub1 : Nat.Partrec.Code.evaln (k + 1) subCode (Nat.pair e r)
      = some (e - r) := by
    apply evaln_subCode
    · have h3 := pair3_le (M := 4 * U + 4) (x := e) (y := r + 1) (z := e)
        (t := r + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := e + 1) (y := e + 1) (z := e + 1)
        (t := (e + 1) + r) (by omega) (by omega) (by omega) (by omega)
      omega
  have hinner : Nat.Partrec.Code.evaln (k + 1) (.comp subCode idPairCode)
      (Nat.pair e r) = some (e - r) :=
    evaln_comp_of hpairk hid hsub1
  have hleft : Nat.Partrec.Code.evaln (k + 1) Nat.Partrec.Code.left
      (Nat.pair e r) = some e := by
    have hh := evaln_left_of hpairk
    rwa [Nat.unpair_pair] at hh
  have hpairc : Nat.Partrec.Code.evaln (k + 1)
      (.pair Nat.Partrec.Code.left (.comp subCode idPairCode)) (Nat.pair e r)
      = some (Nat.pair e (e - r)) :=
    evaln_pair_of hpairk hleft hinner
  have hsub2 : Nat.Partrec.Code.evaln (k + 1) subCode (Nat.pair e (e - r))
      = some (e - (e - r)) := by
    apply evaln_subCode
    · have h3 := pair3_le (M := 4 * U + 4) (x := e) (y := (e - r) + 1) (z := e)
        (t := (e - r) + 1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have h3 := pair3_le (M := 4 * U + 4) (x := e + 1) (y := e + 1) (z := e + 1)
        (t := (e + 1) + (e - r)) (by omega) (by omega) (by omega) (by omega)
      omega
  exact evaln_comp_of hpairk hpairc hsub2

/-- Single-entry reject test: `1 - min (dist) 1`; zero iff the
encoded input differs from the encoded entry `n0`. -/
def neEntryCode (n0 : Nat) : Nat.Partrec.Code :=
  .comp subCode (.pair (constCode 1)
    (.comp minCode (.pair (entryDistCode n0) (constCode 1))))

theorem evaln_neEntryCode {U k a b n0 : Nat}
    (hk : fuelBoundNat (4 * U + 4) ≤ k)
    (hN : Nat.pair a b ≤ U) (hn0 : n0 ≤ U) (hU : 1 ≤ U) :
    Nat.Partrec.Code.evaln (k + 1) (neEntryCode n0) (Nat.pair a b)
      = some (1 - (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1))) := by
  have hNk : Nat.pair a b ≤ k := by
    have hge := fuelBoundNat_ge (4 * U + 4)
    omega
  have h1k : 1 ≤ k := by
    have hge := fuelBoundNat_ge (4 * U + 4)
    omega
  have hdist := evaln_entryDistCode hk hN hn0
  have hdistle : (Nat.pair a b - n0) + (n0 - Nat.pair a b) ≤ 2 * U := by omega
  have hpair1 : Nat.Partrec.Code.evaln (k + 1)
      (.pair (entryDistCode n0) (constCode 1)) (Nat.pair a b)
      = some (Nat.pair ((Nat.pair a b - n0) + (n0 - Nat.pair a b)) 1) :=
    evaln_pair_of hNk hdist (evaln_constCode hNk h1k)
  have hmin := evaln_minCode hk hdistle (r := 1) (by omega)
  have hcompmin : Nat.Partrec.Code.evaln (k + 1)
      (.comp minCode (.pair (entryDistCode n0) (constCode 1))) (Nat.pair a b)
      = some (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)) :=
    evaln_comp_of hNk hpair1 hmin
  have hpair2 : Nat.Partrec.Code.evaln (k + 1)
      (.pair (constCode 1)
        (.comp minCode (.pair (entryDistCode n0) (constCode 1)))) (Nat.pair a b)
      = some (Nat.pair 1 (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1))) :=
    evaln_pair_of hNk (evaln_constCode hNk h1k) hcompmin
  have hsub : Nat.Partrec.Code.evaln (k + 1) subCode
      (Nat.pair 1 (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
        - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)))
      = some (1 - (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1))) := by
    apply evaln_subCode
    · have hm : ((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1) ≤ 1 := by omega
      have h3 := pair3_le (M := 4 * U + 4) (x := 1)
        (y := (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)) + 1) (z := 1)
        (t := (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)) + 1)
        (by omega) (by omega) (by omega) (by omega)
      omega
    · have hm : ((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1) ≤ 1 := by omega
      have h3 := pair3_le (M := 4 * U + 4) (x := 1 + 1) (y := 1 + 1) (z := 1 + 1)
        (t := (1 + 1) + (((Nat.pair a b - n0) + (n0 - Nat.pair a b))
          - (((Nat.pair a b - n0) + (n0 - Nat.pair a b)) - 1)))
        (by omega) (by omega) (by omega) (by omega)
      omega
  exact evaln_comp_of hNk hpair2 hsub

/-! ## The uniform table codes -/

/-- Accept-table checker: fold of entry distances by `minCode`;
constant `1` (reject) on the empty table. -/
def tableCode : List Cost → Nat.Partrec.Code
  | [] => constCode 1
  | c :: T => .comp minCode (.pair (entryDistCode (Nat.pair c.1 c.2)) (tableCode T))

/-- Reject-table checker: sum of single-entry reject tests by
S19 `addCode`; constant `0` (accept) on the empty table. -/
def rejTableCode : List Cost → Nat.Partrec.Code
  | [] => constCode 0
  | c :: T => .comp addCode (.pair (neEntryCode (Nat.pair c.1 c.2)) (rejTableCode T))

theorem evaln_tableCode : ∀ (T : List Cost) (a b k : Nat),
    fuelBoundNat (4 * tableU T (a + b) + 4) ≤ k →
    ∃ y, Nat.Partrec.Code.evaln (k + 1) (tableCode T) (Nat.pair a b) = some y
      ∧ (y = 0 ↔ (a, b) ∈ T) ∧ y ≤ tableU T (a + b) := by
  intro T
  induction T with
  | nil =>
    intro a b k hk
    have hNk : Nat.pair a b ≤ k := by
      have h1 := pair_le_tableU [] a b
      have hge := fuelBoundNat_ge (4 * tableU [] (a + b) + 4)
      omega
    have h1k : 1 ≤ k := by
      have hge := fuelBoundNat_ge (4 * tableU [] (a + b) + 4)
      omega
    refine ⟨1, evaln_constCode hNk h1k, by simp, by
      unfold tableU
      omega⟩
  | cons c T ih =>
    intro a b k hk
    have hUmono : tableU T (a + b) ≤ tableU (c :: T) (a + b) :=
      tableU_cons_mono c T (a + b)
    have hkT : fuelBoundNat (4 * tableU T (a + b) + 4) ≤ k := by
      have hmono := fuelBoundNat_mono (M := 4 * tableU T (a + b) + 4)
        (M' := 4 * tableU (c :: T) (a + b) + 4) (by omega)
      omega
    obtain ⟨r, hr, hr0, hrle⟩ := ih a b k hkT
    have hN : Nat.pair a b ≤ tableU (c :: T) (a + b) := pair_le_tableU _ a b
    have hn0 : Nat.pair c.1 c.2 ≤ tableU (c :: T) (a + b) :=
      enc_le_tableU (by simp) _
    have hNk : Nat.pair a b ≤ k := by
      have hge := fuelBoundNat_ge (4 * tableU (c :: T) (a + b) + 4)
      omega
    have hentry := evaln_entryDistCode hk hN hn0
    have hele : (Nat.pair a b - Nat.pair c.1 c.2)
        + (Nat.pair c.1 c.2 - Nat.pair a b) ≤ 2 * tableU (c :: T) (a + b) := by
      omega
    have hpairc : Nat.Partrec.Code.evaln (k + 1)
        (.pair (entryDistCode (Nat.pair c.1 c.2)) (tableCode T)) (Nat.pair a b)
        = some (Nat.pair ((Nat.pair a b - Nat.pair c.1 c.2)
            + (Nat.pair c.1 c.2 - Nat.pair a b)) r) :=
      evaln_pair_of hNk hentry hr
    have hmin := evaln_minCode hk hele (r := r) (by omega)
    have hcomp : Nat.Partrec.Code.evaln (k + 1)
        (.comp minCode (.pair (entryDistCode (Nat.pair c.1 c.2)) (tableCode T)))
        (Nat.pair a b)
        = some (((Nat.pair a b - Nat.pair c.1 c.2)
            + (Nat.pair c.1 c.2 - Nat.pair a b))
            - (((Nat.pair a b - Nat.pair c.1 c.2)
              + (Nat.pair c.1 c.2 - Nat.pair a b)) - r)) :=
      evaln_comp_of hNk hpairc hmin
    refine ⟨((Nat.pair a b - Nat.pair c.1 c.2)
        + (Nat.pair c.1 c.2 - Nat.pair a b))
        - (((Nat.pair a b - Nat.pair c.1 c.2)
          + (Nat.pair c.1 c.2 - Nat.pair a b)) - r), hcomp, ?_, by omega⟩
    have hpairEq : (Nat.pair a b = Nat.pair c.1 c.2) ↔ (a, b) = c := by
      constructor
      · intro h
        have hh := congrArg Nat.unpair h
        simp only [Nat.unpair_pair] at hh
        simpa using hh
      · intro h
        have ha : a = c.1 := congrArg Prod.fst h
        have hb : b = c.2 := congrArg Prod.snd h
        rw [ha, hb]
    have he0 : ((Nat.pair a b - Nat.pair c.1 c.2)
        + (Nat.pair c.1 c.2 - Nat.pair a b) = 0)
        ↔ (a, b) = c := by
      constructor
      · intro h
        apply hpairEq.mp
        omega
      · intro h
        have hh : Nat.pair a b = Nat.pair c.1 c.2 := hpairEq.mpr h
        omega
    rw [List.mem_cons, ← hr0]
    constructor
    · intro hy
      by_cases hr' : r = 0
      · exact Or.inr hr'
      · exact Or.inl (he0.mp (by omega))
    · intro h
      rcases h with h | h
      · have he00 := he0.mpr h
        omega
      · omega

theorem evaln_rejTableCode : ∀ (T : List Cost) (a b k : Nat),
    fuelBoundNat (4 * tableU T (a + b) + 4) ≤ k →
    ∃ y, Nat.Partrec.Code.evaln (k + 1) (rejTableCode T) (Nat.pair a b) = some y
      ∧ (y = 0 ↔ (a, b) ∉ T) ∧ y ≤ T.length := by
  intro T
  induction T with
  | nil =>
    intro a b k hk
    have hNk : Nat.pair a b ≤ k := by
      have h1 := pair_le_tableU [] a b
      have hge := fuelBoundNat_ge (4 * tableU [] (a + b) + 4)
      omega
    have h0k : 0 ≤ k := Nat.zero_le _
    exact ⟨0, evaln_constCode hNk h0k, by simp, le_refl 0⟩
  | cons c T ih =>
    intro a b k hk
    have hUmono : tableU T (a + b) ≤ tableU (c :: T) (a + b) :=
      tableU_cons_mono c T (a + b)
    have hkT : fuelBoundNat (4 * tableU T (a + b) + 4) ≤ k := by
      have hmono := fuelBoundNat_mono (M := 4 * tableU T (a + b) + 4)
        (M' := 4 * tableU (c :: T) (a + b) + 4) (by omega)
      omega
    obtain ⟨r, hr, hr0, hrle⟩ := ih a b k hkT
    have hN : Nat.pair a b ≤ tableU (c :: T) (a + b) := pair_le_tableU _ a b
    have hn0 : Nat.pair c.1 c.2 ≤ tableU (c :: T) (a + b) :=
      enc_le_tableU (by simp) _
    have hNk : Nat.pair a b ≤ k := by
      have hge := fuelBoundNat_ge (4 * tableU (c :: T) (a + b) + 4)
      omega
    have hU1 : 1 ≤ tableU (c :: T) (a + b) := by
      unfold tableU
      omega
    have hne := evaln_neEntryCode hk hN hn0 hU1
    -- abbreviations for the distance and its min-with-1 form
    set d := (Nat.pair a b - Nat.pair c.1 c.2)
      + (Nat.pair c.1 c.2 - Nat.pair a b) with hd
    set x := 1 - (d - (d - 1)) with hx
    have hxle : x ≤ 1 := by omega
    have hpairc : Nat.Partrec.Code.evaln (k + 1)
        (.pair (neEntryCode (Nat.pair c.1 c.2)) (rejTableCode T)) (Nat.pair a b)
        = some (Nat.pair x r) :=
      evaln_pair_of hNk hne hr
    have haddbound : Nat.pair x (Nat.pair r (x + r)) < k + 1 := by
      have hmeas : r ≤ tableU (c :: T) (a + b) := by
        have hlen : T.length ≤ tableMeasure (c :: T) := by
          unfold tableMeasure
          simp only [List.length_cons]
          omega
        have hUge : tableMeasure (c :: T) ≤ tableU (c :: T) (a + b) := by
          unfold tableU
          omega
        omega
      have h3 := pair3_le (M := 4 * tableU (c :: T) (a + b) + 4)
        (x := x) (y := r) (z := x + r) (t := 0)
        (by omega) (by omega) (by omega) (by omega)
      omega
    have hadd : Nat.Partrec.Code.evaln (k + 1) addCode (Nat.pair x r)
        = some (x + r) := evaln_addCode _ _ _ haddbound
    have hcomp : Nat.Partrec.Code.evaln (k + 1)
        (.comp addCode (.pair (neEntryCode (Nat.pair c.1 c.2)) (rejTableCode T)))
        (Nat.pair a b) = some (x + r) :=
      evaln_comp_of hNk hpairc hadd
    refine ⟨x + r, hcomp, ?_, by simp only [List.length_cons]; omega⟩
    have hpairEq : (Nat.pair a b = Nat.pair c.1 c.2) ↔ (a, b) = c := by
      constructor
      · intro h
        have hh := congrArg Nat.unpair h
        simp only [Nat.unpair_pair] at hh
        simpa using hh
      · intro h
        have ha : a = c.1 := congrArg Prod.fst h
        have hb : b = c.2 := congrArg Prod.snd h
        rw [ha, hb]
    have hx0 : x = 0 ↔ (a, b) ≠ c := by
      constructor
      · intro h hceq
        have hh : Nat.pair a b = Nat.pair c.1 c.2 := hpairEq.mpr hceq
        omega
      · intro h
        have hd0 : d ≠ 0 := by
          intro hd0
          apply h
          apply hpairEq.mp
          omega
        omega
    constructor
    · intro hsum hmem
      rw [List.mem_cons] at hmem
      have hx00 : x = 0 := by omega
      have hr00 : r = 0 := by omega
      rcases hmem with hmem | hmem
      · exact (hx0.mp hx00) hmem
      · exact (hr0.mp hr00) hmem
    · intro hnot
      have hne1 : (a, b) ≠ c := by
        intro hceq
        apply hnot
        rw [List.mem_cons]
        exact Or.inl hceq
      have hnotT : (a, b) ∉ T := by
        intro hmem
        apply hnot
        rw [List.mem_cons]
        exact Or.inr hmem
      have hx00 : x = 0 := hx0.mpr hne1
      have hr00 : r = 0 := hr0.mpr hnotT
      omega

/-! ## The table polynomial and the `TMConstructivePoly` bridges -/

/-- The fuel polynomial for table `T`: its value at input size `s`
is `fuelBoundNat (4 * tableU T s + 4) + 1`, an explicit degree-8
expression in `s + tableMeasure T` (degree 8 in `s` for fixed `T`,
coefficients depending on the fixed table measure). -/
noncomputable def tablePoly (T : List Cost) : Polynomial Nat :=
  let C : Polynomial Nat := (tableMeasure T : Polynomial Nat)
  let U : Polynomial Nat := 2 * (Polynomial.X + C + 2) ^ 2 + Polynomial.X + C + 10
  let M : Polynomial Nat := 4 * U + 4
  (4 * (M + 2) ^ 2 + 3) ^ 2 + M + 3

theorem tablePoly_eval (T : List Cost) (s : Nat) :
    (tablePoly T).eval s = fuelBoundNat (4 * tableU T s + 4) + 1 := by
  unfold tablePoly tableU fuelBoundNat
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_natCast,
    Nat.cast_id]
  ring

/-- Poly-fuel form of the accept-table checker (the OCode half of
an S34-style `TM2SimByOCode` instance; the TM2 machine half is the
missing lemma named in the header). -/
theorem evaln_tableCode_poly (T : List Cost) (a b : Nat) :
    ∃ y, Nat.Partrec.Code.evaln ((tablePoly T).eval (a + b)) (tableCode T)
        (Nat.pair a b) = some y ∧ (y = 0 ↔ (a, b) ∈ T) := by
  obtain ⟨y, hy, hy0, -⟩ := evaln_tableCode T a b
    (fuelBoundNat (4 * tableU T (a + b) + 4)) le_rfl
  rw [tablePoly_eval]
  exact ⟨y, hy, hy0⟩

/-- Bridge, accept form (uniform in the table): any slot whose
`Qb` agrees with membership in the accept table `T` at EVERY cost
is `TMConstructivePoly`, via `tableCode T` at fuel `tablePoly T`. -/
theorem tmConstructivePoly_of_acceptTable (S : SlotData) (T : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∈ T)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_code_poly S (tableCode T) (tablePoly T)
  intro c
  obtain ⟨y, hy, hy0⟩ := evaln_tableCode_poly T c.1 c.2
  refine ⟨y, hy, ?_⟩
  rw [hS c]
  have heta : (c.1, c.2) = c := Prod.eta c
  rw [heta] at hy0
  exact hy0

/-- Bridge, reject form (uniform in the table): any slot whose
`Qb` agrees with nonmembership in the reject table `T` at EVERY
cost is `TMConstructivePoly`, via `rejTableCode T`. -/
theorem tmConstructivePoly_of_rejectTable (S : SlotData) (T : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ T)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_code_poly S (rejTableCode T) (tablePoly T)
  intro c
  obtain ⟨y, hy, hy0, -⟩ := evaln_rejTableCode T c.1 c.2
    (fuelBoundNat (4 * tableU T (c.1 + c.2) + 4)) le_rfl
  rw [tablePoly_eval]
  refine ⟨y, hy, ?_⟩
  rw [hS c]
  have heta : (c.1, c.2) = c := Prod.eta c
  rw [heta] at hy0
  exact hy0

/-! ## Exhibits -/

/-- The generated clock-3 empty spectrum as DATA (item1_03, C1
point): the generated table `spectrumCosts empty 3` over
`codesUpTo 2` in CandidatePhaseShadow, computed by `#eval` this
loop (recorded in papers/loop_fintable_01.md), deduplicated:
`[(3, 0), (3, 1)]`. Completeness landed meanwhile in the sister
room (commit a39eea76, CandidateAttainShadow: `clock3_complete`,
the generated table exhausts all codes of size `≤ 2` at clock 3);
it is credited here, not imported or reproved in this file. The
identification `∀ c, AttainableAtClock3 c ↔ c ∈ clock3Table` is
that sister theorem composed with the deduplication above. -/
theorem tmConstructivePoly_of_falseSet (S : SlotData) (F : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ F)) :
    TMConstructivePoly S :=
  tmConstructivePoly_of_rejectTable S F hS

end FintableReplay

namespace Tm2Replay

/-! ### TM2 finite-table checker construction
(TM2TableShadow lines 80-548: 	abBound/	abCap counting state,
	mTable machine, phase/run lemmas, 	mTable_run,
	m2ConstructivePoly_of_table, 	m2ConstructivePoly_of_rejectTable). -/

def tabBound : List Cost → Nat
  | [] => 0
  | c :: T => max (max c.1 c.2) (tabBound T)

theorem mem_entry_le_tabBound {c : Cost} {T : List Cost} (hc : c ∈ T) :
    c.1 ≤ tabBound T ∧ c.2 ≤ tabBound T := by
  induction T with
  | nil => simp at hc
  | cons d T ih =>
    rw [List.mem_cons] at hc
    unfold tabBound
    rcases hc with rfl | hc
    · constructor
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · obtain ⟨h1, h2⟩ := ih hc
      exact ⟨le_trans h1 (le_max_right _ _), le_trans h2 (le_max_right _ _)⟩

/-! ## The state type and capped counting -/

/-- Per-table finite state: capped `a`-count, capped `b`-count,
separator-seen flag, end-of-input flag. -/
abbrev TabState (T : List Cost) :=
  Fin (tabBound T + 2) × Fin (tabBound T + 2) × Fin 2 × Fin 2

/-- The capped count of `n`: `min n (B+1)`, so the value `B+1`
is the saturation sentinel ("more than any entry coordinate"). -/
def tabCap (T : List Cost) (n : Nat) : Fin (tabBound T + 2) :=
  ⟨min n (tabBound T + 1), by
    have h := Nat.min_le_right n (tabBound T + 1)
    omega⟩

theorem tabCap_val (T : List Cost) (n : Nat) :
    (tabCap T n).val = min n (tabBound T + 1) := rfl

/-- One capped increment: `min (v+1) (B+1)`. -/
def tabInc {B : Nat} (v : Fin (B + 2)) : Fin (B + 2) :=
  ⟨min (v.val + 1) (B + 1), by
    have h := Nat.min_le_right (v.val + 1) (B + 1)
    omega⟩

theorem tabInc_tabCap (T : List Cost) (n : Nat) :
    tabInc (tabCap T n) = tabCap T (n + 1) := by
  apply Fin.ext
  simp only [tabInc, tabCap]
  omega

/-- Initial state of `tmTable T`: both counts zero, no separator,
not done. -/
def tabInitial (T : List Cost) : TabState T :=
  (tabCap T 0, tabCap T 0, 0, 0)

/-- Peeked-state update: end of input sets the done flag; the
separator sets the separator flag; a `1` increments the `a`-count
before the separator and the `b`-count after it (both capped). -/
def tabUpdate (T : List Cost) : TabState T → Option (Fin 2) → TabState T
  | s, none => (s.1, s.2.1, s.2.2.1, 1)
  | s, some x =>
    if x = 0 then (s.1, s.2.1, 1, 0)
    else if s.2.2.1 = 0 then (tabInc s.1, s.2.1, 0, 0)
    else (s.1, tabInc s.2.1, 1, 0)

/-- Verdict on capped counts: `0` (accept) iff neither count is
saturated past `B` and the counted pair is an entry of `T`. -/
def tabVerdict (T : List Cost) (x y : Fin (tabBound T + 2)) : Fin 2 :=
  if x.val ≤ tabBound T ∧ y.val ≤ tabBound T ∧ (x.val, y.val) ∈ T
  then 0 else 1

theorem tabVerdict_tabCap_eq_zero_iff (T : List Cost) (a b : Nat) :
    tabVerdict T (tabCap T a) (tabCap T b) = 0 ↔ (a, b) ∈ T := by
  unfold tabVerdict
  rw [tabCap_val, tabCap_val]
  constructor
  · intro h
    split_ifs at h with hcond
    · obtain ⟨ha, hb, hmem⟩ := hcond
      have haB : a ≤ tabBound T := by
        by_contra hgt
        have hgt2 : tabBound T < a := by omega
        have hmin : min a (tabBound T + 1) = tabBound T + 1 :=
          min_eq_right (by omega)
        omega
      have hbB : b ≤ tabBound T := by
        by_contra hgt
        have hgt2 : tabBound T < b := by omega
        have hmin : min b (tabBound T + 1) = tabBound T + 1 :=
          min_eq_right (by omega)
        omega
      rw [min_eq_left (by omega : a ≤ tabBound T + 1),
        min_eq_left (by omega : b ≤ tabBound T + 1)] at hmem
      exact hmem
    · simp at h
  · intro hmem
    obtain ⟨ha, hb⟩ := mem_entry_le_tabBound hmem
    have hcond : min a (tabBound T + 1) ≤ tabBound T
        ∧ min b (tabBound T + 1) ≤ tabBound T
        ∧ (min a (tabBound T + 1), min b (tabBound T + 1)) ∈ T := by
      rw [min_eq_left (by omega : a ≤ tabBound T + 1),
        min_eq_left (by omega : b ≤ tabBound T + 1)]
      exact ⟨ha, hb, hmem⟩
    simp [hcond]

theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem tabVerdict_tabCap (T : List Cost) (a b : Nat) :
    tabVerdict T (tabCap T a) (tabCap T b)
      = if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2) := by
  by_cases h : (a, b) ∈ T
  · rw [if_pos h]
    exact (tabVerdict_tabCap_eq_zero_iff T a b).mpr h
  · rw [if_neg h]
    have h1 : tabVerdict T (tabCap T a) (tabCap T b) ≠ 0 := by
      intro h0
      exact h ((tabVerdict_tabCap_eq_zero_iff T a b).mp h0)
    rcases fin2_eq_zero_or_one (tabVerdict T (tabCap T a) (tabCap T b)) with h0 | h0
    · exact absurd h0 h1
    · exact h0

/-! ## The uniform machine -/

/-- The single looping statement of `tmTable T`: peek, update the
capped counts, and either pop-and-loop or (at end of input)
push the verdict and halt. -/
def tm2TableStmt (T : List Cost) :
    Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) (Fin 2) (TabState T) 0 :=
  .peek 0 (tabUpdate T)
    (.branch (fun s => s.2.2.2 = 1)
      (.push 1 (fun s => tabVerdict T s.1 s.2.1)
        (.load (fun _ => tabInitial T) .halt))
      (.pop 0 (fun s _ => (s.1, s.2.1, s.2.2.1, 0)) (.goto (fun _ => 0))))

/-- The uniform finite-table TM2 machine: one construction,
finite (per fixed table) labels `Fin 2`, stacks `Fin 2`, and
state `TabState T`. -/
def tmTable (T : List Cost) : Turing.BoolOracleFinTM2 where
  K := Fin 2
  KDecidableEq := inferInstance
  KFin := inferInstance
  k₀ := 0
  k₁ := 1
  kq := 0
  Γ := fun _ => Fin 2
  Γk₀Fin := inferInstance
  queryAlpha := fin2EquivBool
  Λ := Fin 2
  ΛFin := inferInstance
  main := 0
  σ := TabState T
  σFin := inferInstance
  initialState := tabInitial T
  m := fun _ => tm2TableStmt T

/-- Looping configuration: label 0, state `s`, input on stack 0. -/
def tabCfg (T : List Cost) (inp : List (Fin 2)) (s : TabState T) :
    (tmTable T).Cfg :=
  ⟨some (0 : Fin 2), s, fun k : Fin 2 => if k = 0 then inp else []⟩

/-- Halted configuration with output `out` on stack 1. -/
def tabHaltCfg (T : List Cost) (out : List (Fin 2)) : (tmTable T).Cfg :=
  ⟨none, tabInitial T, fun k : Fin 2 => if k = 0 then [] else out⟩

theorem tmTable_step_one_a (T : List Cost)
    (x y : Fin (tabBound T + 2)) (rest : List (Fin 2)) :
    (tmTable T).step (fun _ => false)
        (tabCfg T (1 :: rest) (x, y, 0, 0))
      = some (tabCfg T rest (tabInc x, y, 0, 0)) := by
  simp [tmTable, tm2TableStmt, tabCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto,
    tabUpdate]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem tmTable_step_sep (T : List Cost)
    (x y : Fin (tabBound T + 2)) (rest : List (Fin 2)) :
    (tmTable T).step (fun _ => false)
        (tabCfg T (0 :: rest) (x, y, 0, 0))
      = some (tabCfg T rest (x, y, 1, 0)) := by
  simp [tmTable, tm2TableStmt, tabCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_goto, tabUpdate]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem tmTable_step_one_b (T : List Cost)
    (x y : Fin (tabBound T + 2)) (rest : List (Fin 2)) :
    (tmTable T).step (fun _ => false)
        (tabCfg T (1 :: rest) (x, y, 1, 0))
      = some (tabCfg T rest (x, tabInc y, 1, 0)) := by
  simp [tmTable, tm2TableStmt, tabCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_goto, tabUpdate]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem tmTable_step_none (T : List Cost)
    (x y : Fin (tabBound T + 2)) (p : Fin 2) :
    (tmTable T).step (fun _ => false) (tabCfg T [] (x, y, p, 0))
      = some (tabHaltCfg T [tabVerdict T x y]) := by
  simp [tmTable, tm2TableStmt, tabCfg, tabHaltCfg,
    Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_push,
    Turing.OracleTM2.stepAux_load, Turing.OracleTM2.stepAux_halt,
    tabUpdate]
  have hstk : (Function.update (fun _ : Fin 2 => ([] : List (Fin 2)))
        1 [tabVerdict T x y])
      = (fun k : Fin 2 => if k = 0 then [] else [tabVerdict T x y]) := by
    funext k
    fin_cases k <;> simp [Function.update]
  rw [hstk]

/-! ## Phase inductions (S20/S23/S24 pattern) -/

/-- Phase A: count `a` ones (capped) and consume the separator,
in `a + 1` steps. -/
theorem tmTable_phase_a (T : List Cost) :
    ∀ (a m : Nat) (rest : List (Fin 2)) (y : Fin (tabBound T + 2)),
      tm2Run (tmTable T) (fun _ => false) (a + 1)
          (tabCfg T (List.replicate a (1 : Fin 2) ++ [0] ++ rest)
            (tabCap T m, y, 0, 0))
        = some (tabCfg T rest (tabCap T (m + a), y, 1, 0)) := by
  intro a
  induction a with
  | zero =>
    intro m rest y
    show (tmTable T).step (fun _ => false)
        (tabCfg T ([0] ++ rest) (tabCap T m, y, 0, 0)) = _
    rw [show ([0] ++ rest) = (0 : Fin 2) :: rest from rfl,
      tmTable_step_sep]
    simp
  | succ a iha =>
    intro m rest y
    have hrun : tm2Run (tmTable T) (fun _ => false) (a + 2)
          (tabCfg T (List.replicate (a + 1) (1 : Fin 2) ++ [0] ++ rest)
            (tabCap T m, y, 0, 0))
        = tm2Run (tmTable T) (fun _ => false) (a + 1)
            (tabCfg T (List.replicate a (1 : Fin 2) ++ [0] ++ rest)
              (tabCap T (m + 1), y, 0, 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (a + 1) (1 : Fin 2) ++ [0] ++ rest
            = 1 :: (List.replicate a (1 : Fin 2) ++ [0] ++ rest) from rfl,
        tmTable_step_one_a, tabInc_tabCap]
      rfl
    rw [hrun, iha (m + 1) rest y]
    congr 1
    congr 1
    congr 1
    congr 1
    rw [show m + (a + 1) = m + 1 + a from by omega]

/-- Phase B: count `b` ones (capped) after the separator, then
the final empty peek pushes the verdict and halts, in `b + 1`
steps. -/
theorem tmTable_phase_b (T : List Cost) :
    ∀ (b m : Nat) (x : Fin (tabBound T + 2)),
      tm2Run (tmTable T) (fun _ => false) (b + 1)
          (tabCfg T (List.replicate b (1 : Fin 2)) (x, tabCap T m, 1, 0))
        = some (tabHaltCfg T [tabVerdict T x (tabCap T (m + b))]) := by
  intro b
  induction b with
  | zero =>
    intro m x
    show (tmTable T).step (fun _ => false)
        (tabCfg T [] (x, tabCap T m, 1, 0)) = _
    rw [tmTable_step_none]
    simp
  | succ b ihb =>
    intro m x
    have hrun : tm2Run (tmTable T) (fun _ => false) (b + 2)
          (tabCfg T (List.replicate (b + 1) (1 : Fin 2)) (x, tabCap T m, 1, 0))
        = tm2Run (tmTable T) (fun _ => false) (b + 1)
            (tabCfg T (List.replicate b (1 : Fin 2))
              (x, tabCap T (m + 1), 1, 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (b + 1) (1 : Fin 2)
            = 1 :: List.replicate b (1 : Fin 2) from rfl,
        tmTable_step_one_b, tabInc_tabCap]
      rfl
    rw [hrun, ihb (m + 1) x]
    congr 1
    congr 1
    congr 1
    rw [show m + (b + 1) = m + 1 + b from by omega]

/-! ## (M1) Run characterization -/

/-- (M1) Run characterization: from the initial configuration on
the unary encoding `1^a 0 1^b`, `tmTable T` reaches the halt
configuration pushing `0` iff `(a, b) ∈ T`, else pushing `1`,
in exactly `a + b + 2` steps. -/
theorem tmTable_run (T : List Cost) (a b : Nat) :
    tm2Run (tmTable T) (fun _ => false) (a + b + 2)
        ((tmTable T).initList
          (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2)))
      = some ((tmTable T).haltList
          [if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2)]) := by
  have hinit : (tmTable T).initList
        (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
      = tabCfg T (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          (tabCap T 0, tabCap T 0, 0, 0) := by
    simp only [tmTable, Turing.BoolOracleFinTM2.initList_def, tabCfg,
      tabInitial]
    congr 1
    funext k
    fin_cases k <;> simp
  have hhalt : (tmTable T).haltList
        [if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2)]
      = tabHaltCfg T [if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2)] := by
    simp only [tmTable, Turing.BoolOracleFinTM2.haltList_def, tabHaltCfg,
      tabInitial]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hinit, hhalt]
  have hA := tmTable_phase_a T a 0 (List.replicate b (1 : Fin 2)) (tabCap T 0)
  have hrun1 : tm2Run (tmTable T) (fun _ => false) (a + b + 2)
        (tabCfg T (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          (tabCap T 0, tabCap T 0, 0, 0))
      = tm2Run (tmTable T) (fun _ => false) (b + 1)
          (tabCfg T (List.replicate b (1 : Fin 2))
            (tabCap T (0 + a), tabCap T 0, 1, 0)) := by
    have hA' : (fun oc => oc.bind ((tmTable T).step (fun _ => false)))^[a + 1]
        (some (tabCfg T
          (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          (tabCap T 0, tabCap T 0, 0, 0)))
      = some (tabCfg T (List.replicate b (1 : Fin 2))
          (tabCap T (0 + a), tabCap T 0, 1, 0)) := by
      simpa [tm2Run] using hA
    simp only [tm2Run]
    rw [show a + b + 2 = (b + 1) + (a + 1) from by omega,
      Function.iterate_add_apply, hA']
  rw [hrun1]
  have hB := tmTable_phase_b T b 0 (tabCap T (0 + a))
  have hfin : tabVerdict T (tabCap T (0 + a)) (tabCap T (0 + b))
      = if (a, b) ∈ T then (0 : Fin 2) else 1 := by
    simp only [Nat.zero_add]
    exact tabVerdict_tabCap T a b
  rw [hB, hfin]

/-! ## (M2) Halt uniqueness -/

/-- Halted configurations are step-irreducible for `tmTable T`
(the S32-style lemma, per table). -/
theorem tmTable_step_none_of_halted (T : List Cost) (cfg : (tmTable T).Cfg)
    (hcfg : cfg.1 = none) :
    (tmTable T).step (fun _ => false) cfg = none := by
  obtain ⟨l, v, S⟩ := cfg
  cases l with
  | none => rfl
  | some l => simp at hcfg

/-- (M2) Halt uniqueness for `tmTable T`: the generic
`tm2Run_halt_unique` (SlotIIAtom S32) applied to the (M1) run.
Any halted configuration reachable from the initial
configuration on `1^a 0 1^b` is reached in exactly `a + b + 2`
steps and equals the (M1) halt configuration. -/
theorem tmTable_halt_unique (T : List Cost) (a b : Nat)
    {t : Nat} {cfg : (tmTable T).Cfg}
    (hrun : tm2Run (tmTable T) (fun _ => false) t
        ((tmTable T).initList
          (List.replicate a (1 : Fin 2) ++ [0]
            ++ List.replicate b (1 : Fin 2)))
      = some cfg)
    (hhalt : cfg.1 = none) :
    t = a + b + 2 ∧ cfg = (tmTable T).haltList
      [if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2)] :=
  tm2Run_halt_unique (tmTable_step_none_of_halted T)
    (tmTable_run T a b) rfl hrun hhalt

/-! ## Bridge to `TM2ConstructivePoly` (S31 shape) -/

/-- Bridge: any slot whose `Qb` agrees with membership in the
finite table `T` at EVERY cost is `TM2ConstructivePoly`, via
`tmTable T` at the explicit polynomial `p = X + 1` in the unary
input length `a + b + 1` (run time `a + b + 2`, independent of
the table; the table is paid in the finite state cardinality,
see the header). -/
theorem tm2ConstructivePoly_of_table (S : SlotData) (T : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∈ T)) :
    TM2ConstructivePoly S := by
  refine ⟨tmTable T, Polynomial.X + 1,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((0 : Fin 2) : (tmTable T).Γ (tmTable T).k₁),
    ((1 : Fin 2) : (tmTable T).Γ (tmTable T).k₁),
    by
      intro h
      have h' : (0 : Fin 2) = 1 := h
      exact (by decide : (0 : Fin 2) ≠ 1) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨(tmTable T).haltList
      [if (c.1, c.2) ∈ T then (0 : Fin 2) else (1 : Fin 2)],
    c.1 + c.2 + 2, ?_, tmTable_run T c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 1 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 2 := by simp
    omega
  · have heta : (c.1, c.2) = c := Prod.eta c
    by_cases hq : S.Qb c = true
    · have hp : c ∈ T := (hS c).mp hq
      have hp' : (c.1, c.2) ∈ T := by rwa [heta]
      simp [Turing.BoolOracleFinTM2.haltList, tmTable, hq, hp']
    · have hp : c ∉ T := fun h => hq ((hS c).mpr h)
      have hp' : (c.1, c.2) ∉ T := by rwa [heta]
      simp [Turing.BoolOracleFinTM2.haltList, tmTable, hq, hp']

/-- Exhibit (concrete property only, as in
`FiniteTableCheckerShadow`): the generated clock-3 table
`[(3, 0), (3, 1)]` as data; any slot whose `Qb` is membership
in it is `TM2ConstructivePoly`. Completeness of the generated
table is the sister room's landed theorem, credited in
`papers/loop_fintable_01.md`, and is NOT reproved here. -/
def clock3Table : List Cost := [(3, 0), (3, 1)]

theorem tm2ConstructivePoly_clock3Table (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∈ clock3Table)) :
    TM2ConstructivePoly S :=
  tm2ConstructivePoly_of_table S clock3Table hS

/-! ## Reject-table bridge (flipped verdict convention)

The accept bridge above needs `Qb c = true ↔ c ∈ T`. The
invention candidates N2/N3/N4 below have COFINITE true sets
(their false sets are finite), so the needed form is the reject
form `Qb c = true ↔ c ∉ F` for a finite false-set table `F`.
No new machine is needed: reuse `tmTable F` (which pushes `0`
iff the input is in `F`) and flip the S31 verdict convention,
taking accept symbol `z = 1` and reject symbol `o = 0`. -/

/-- Reject bridge: any slot whose `Qb` agrees with
NONmembership in the finite false-set table `F` at EVERY cost
is `TM2ConstructivePoly`, via `tmTable F` with flipped verdict
symbols (`z = 1`, `o = 0`) at the same polynomial `p = X + 1`
(steps `a + b + 2` in unary input length `a + b + 1`, from
`tmTable_run`). -/
theorem tm2ConstructivePoly_of_rejectTable (S : SlotData) (F : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ F)) :
    TM2ConstructivePoly S := by
  refine ⟨tmTable F, Polynomial.X + 1,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((1 : Fin 2) : (tmTable F).Γ (tmTable F).k₁),
    ((0 : Fin 2) : (tmTable F).Γ (tmTable F).k₁),
    by
      intro h
      have h' : (1 : Fin 2) = 0 := h
      exact (by decide : (1 : Fin 2) ≠ 0) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨(tmTable F).haltList
      [if (c.1, c.2) ∈ F then (0 : Fin 2) else (1 : Fin 2)],
    c.1 + c.2 + 2, ?_, tmTable_run F c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 1 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 2 := by simp
    omega
  · have heta : (c.1, c.2) = c := Prod.eta c
    by_cases hq : S.Qb c = true
    · have hp : c ∉ F := (hS c).mp hq
      have hp' : (c.1, c.2) ∉ F := by rwa [heta]
      simp [Turing.BoolOracleFinTM2.haltList, tmTable, hq, hp']
    · have hp : c ∈ F := by
        by_contra hnot
        exact hq ((hS c).mpr hnot)
      have hp' : (c.1, c.2) ∈ F := by rwa [heta]
      simp [Turing.BoolOracleFinTM2.haltList, tmTable, hq, hp']

end Tm2Replay

/-! ## 7. B3 checker instantiation at QbBridge (loop_bridgeequiv_02)

Discharge of the B3 checker field for the concrete `QbBridge`
shape, using the replayed constructions of Appendix A:
`FintableReplay.tmConstructivePoly_of_falseSet` (the form of
FiniteTableCheckerShadow `tmConstructivePoly_slotBridgeQb`,
fintable_04) and `Tm2Replay.tm2ConstructivePoly_of_rejectTable`
(the form of TM2TableShadow `tm2ConstructivePoly_slotBridgeQb`,
tm2table_05). Rfl-identification of the Qb spellings (the
bridgetransfer_03 pattern: all spellings are the identical lambda,
closed by `rfl`) is recorded at `slotBridgeQb_Qb_rfl`. -/

/-- Generic carrier slot for a replayed candidate Qb (replayed
from FiniteTableCheckerShadow `falsePairSlot`). -/
def falsePairSlot (Qb : Cost → Bool) (f : Cost)
    (huni : ∀ b : Bool, Qb (if b then (2, 0) else (0, 0)) = true)
    (hnot : Qb f = false)
    (hcheap : bits f ≤ 1 ∧ actions f ≤ 1)
    (hnz : f ≠ (0, 0)) : SlotData where
  Alg := Bool
  cost := fun b => if b then (2, 0) else (0, 0)
  Qb := Qb
  f := f
  universalProof := huni
  hf_notQ := hnot
  hf_cheap := hcheap
  hf_nonzero := hnz
  two_algs := ⟨false, true, by decide⟩
  cost_nonconstant := ⟨false, true, by decide⟩

/-- Bridge false-set table `[(0, 1), (3, 6)]` (replayed
FiniteTableCheckerShadow `bridgeFalseTable`). -/
def bridgeFalseTable : List Cost := [(0, 1), (3, 6)]

/-- `QbBridge` replayed verbatim from BridgeInstShadow section 4. -/
def qBridgeReplay : Cost → Bool :=
  fun c => !(c = (0, 1) || c = (3, 6))

theorem qBridgeReplay_agree (c : Cost) :
    qBridgeReplay c = true ↔ c ∉ bridgeFalseTable := by
  by_cases h1 : c = (0, 1) <;> by_cases h3 : c = (3, 6) <;>
    simp [qBridgeReplay, bridgeFalseTable, h1, h3]

theorem qBridgeReplay_true_of_ne {c : Cost} (h1 : c ≠ (0, 1))
    (h3 : c ≠ (3, 6)) : qBridgeReplay c = true := by
  simp [qBridgeReplay, h1, h3]

/-- Bridge carrier slot mirroring `QbBridge` (replayed
FiniteTableCheckerShadow `slotBridgeQb` form, fintable_04). -/
def slotBridgeQb : SlotData :=
  falsePairSlot qBridgeReplay (0, 1)
    (by intro b; cases b <;> simp [qBridgeReplay])
    (by simp [qBridgeReplay])
    (by simp [bits, actions])
    (by simp)

/-- Rfl identification: the carrier slot's Qb field is
`qBridgeReplay` by construction (bridgetransfer_03 pattern). -/
theorem slotBridgeQb_Qb_rfl : slotBridgeQb.Qb = qBridgeReplay := rfl

/-- B3 DISCHARGED at OCode grade for `QbBridge`: the replayed
fintable_04 construction (`tmConstructivePoly_slotBridgeQb` form)
via `FintableReplay.tmConstructivePoly_of_falseSet`. -/
theorem tmConstructivePoly_slotBridgeQb : TMConstructivePoly slotBridgeQb :=
  FintableReplay.tmConstructivePoly_of_falseSet slotBridgeQb bridgeFalseTable
    qBridgeReplay_agree

/-- B3 DISCHARGED at TM2 grade for `QbBridge`: the replayed
tm2table_05 construction (`tm2ConstructivePoly_slotBridgeQb`
form) via `Tm2Replay.tm2ConstructivePoly_of_rejectTable`. -/
theorem tm2ConstructivePoly_slotBridgeQb : TM2ConstructivePoly slotBridgeQb :=
  Tm2Replay.tm2ConstructivePoly_of_rejectTable slotBridgeQb bridgeFalseTable
    qBridgeReplay_agree

/-- B3 checker field for `QbBridge`, exact `CheckerOf` shape
needed by `MinBridgeData`/`MinBridgeDataOnImage`: unfolded from
the discharged `TMConstructivePoly slotBridgeQb` (the Qb fields
are rfl-identified). -/
theorem checkerOf_qBridge : CheckerOf qBridgeReplay := by
  obtain ⟨chk, p, h⟩ := tmConstructivePoly_slotBridgeQb
  exact ⟨chk, p, h⟩

/-- TM2 checker shape for an arbitrary `Qb` (unfolded
`TM2ConstructivePoly`, SlotIIAtom section 31; replayed
BridgeTransferShadow `TM2CheckerOf`). -/
def TM2CheckerOf (Qb : Cost → Bool) : Prop :=
  ∃ (tm : Turing.BoolOracleFinTM2) (p : Polynomial Nat)
    (enc : Cost → List (tm.Γ tm.k₀)) (z o : tm.Γ tm.k₁),
    z ≠ o ∧
    (∀ c, (enc c).length = c.1 + c.2 + 1) ∧
    ∀ c, ∃ (cfg : tm.Cfg) (t : Nat),
      t ≤ p.eval (c.1 + c.2 + 1) ∧
      tm2Run tm (fun _ => false) t (tm.initList (enc c)) = some cfg ∧
      cfg.stk tm.k₁ = [if Qb c = true then z else o] ∧
      cfg.1 = none

/-- B3 checker at TM2 grade for `QbBridge`, unfolded from the
discharged `TM2ConstructivePoly slotBridgeQb`. -/
theorem tm2CheckerOf_qBridge : TM2CheckerOf qBridgeReplay := by
  obtain ⟨tm, p, enc, z, o, hz, hlen, hex⟩ := tm2ConstructivePoly_slotBridgeQb
  exact ⟨tm, p, enc, z, o, hz, hlen, hex⟩

/-! ## 8. B1 discharge glue (prog / progL, Appendix A replays)

B1-itefree DISCHARGED at sufficient fuel for the `prog` coding
(`CircReplay.prog_tmCost_iteFree`, replayed bridgecoding_02 form).
B1-lazy DISCHARGED exactly on `leakZeroAt` points for `progL`
(replayed bridgecoding_03/04 form); `progL` does not discharge the
general lazy statement (kernel counterexample at `leakCirc`).
`GAP_LAZY_GENERAL` is the remaining named hypothesis, stated
precisely below. The evalT traced characterization
(`exactAt_iff_codeTrace` / `exactAt_iff_codeTrace_circ`,
bridgecoding_11/12) and the per-class list-exactness results
(`lazySelCode_listExactAt`, `rfindSelLeaf_listExactAt`,
bridgecoding_14 sections 33-34) live in the sister-live
BridgeCodingShadow tree and are cited by name in the record; they
are not replayed here (their section spans the evalT/ListExactAt
machinery in that in-flight file). -/

/-- B1-itefree DISCHARGED for `prog` (sufficient-fuel form;
`queriesOf` is definitionally the evalC query count). -/
theorem sufficientFuel_prog : ∀ (c : CircReplay.Circ),
    CircReplay.iteFree c = true → ∀ (O : Nat → Bool) (acode : Nat),
    ∃ F : Nat, tmCost O F (CircReplay.prog acode c) 0
      = (F, CircReplay.queriesOf O (CircReplay.assign acode) c) :=
  fun c hc O acode => CircReplay.prog_tmCost_iteFree hc O acode

/-- B1-lazy at leakZeroAt points, DISCHARGED for `progL`
(replayed bridgecoding_04 form via `progL_exact_iff_leakZeroAt`). -/
theorem b1_lazy_tmCost_at_leakZeroAt (c : CircReplay.Circ)
    (O : Nat → Bool) (acode : Nat)
    (hz : CircReplay.leakZeroAt O (CircReplay.assign acode) c) :
    ∃ F : Nat, tmCost O F (CircReplay.progL acode c) 0
      = (F, CircReplay.queriesOf O (CircReplay.assign acode) c) := by
  obtain ⟨F, hF⟩ :=
    (CircReplay.progL_exact_iff_leakZeroAt c O acode).mpr hz
  exact ⟨F, by rw [tmCost, hF]; rfl⟩

/-- Lazy exactness of `progL` at a point iff `leakZeroAt` there
(replayed characterization; no unconditional exactness claimed). -/
theorem lazy_forced_shape_exact_iff (c : CircReplay.Circ)
    (O : Nat → Bool) (acode : Nat) :
    (∃ F : Nat, OEvalnQ O F (CircReplay.progL acode c) 0
        = some ((if (CircReplay.evalC O (CircReplay.assign acode) c).1
            then 1 else 0),
          CircReplay.queriesOf O (CircReplay.assign acode) c))
      ↔ CircReplay.leakZeroAt O (CircReplay.assign acode) c :=
  CircReplay.progL_exact_iff_leakZeroAt c O acode

/-- Leak witness value: `leakQ` at `leakCirc` under the true
oracle is 2 (lazyQ 4 = evalC queries 2 + leak 2). -/
theorem leakQ_at_leakCirc :
    CircReplay.leakQ (fun _ => true) (CircReplay.assign 0)
      CircReplay.leakCirc = 2 := by
  have hsum := CircReplay.lazyQ_eq_evalC_add_leak CircReplay.leakCirc
    (fun _ => true) (CircReplay.assign 0)
  rw [CircReplay.leakCirc_lazyQ, CircReplay.leakCirc_evalC_queries] at hsum
  omega

/-- `progL` is not lazy-exact at `leakCirc`: the progL route does
not discharge the general lazy statement (no impossibility for
arbitrary codings is claimed). -/
theorem progL_not_exact_at_leakCirc :
    ¬ ∃ F : Nat, OEvalnQ (fun _ => true) F
        (CircReplay.progL 0 CircReplay.leakCirc) 0
      = some ((if (CircReplay.evalC (fun _ => true) (CircReplay.assign 0)
            CircReplay.leakCirc).1 then 1 else 0),
          CircReplay.queriesOf (fun _ => true) (CircReplay.assign 0)
            CircReplay.leakCirc) := by
  rw [lazy_forced_shape_exact_iff]
  intro hz
  have h0 := (CircReplay.leakQ_eq_zero_iff CircReplay.leakCirc
    (fun _ => true) (CircReplay.assign 0)).mpr hz
  rw [leakQ_at_leakCirc] at h0
  exact absurd h0 (by decide)

/-- Remaining named hypothesis GAP_LAZY_GENERAL (count level):
some coding family is value/query exact at sufficient fuel for
ALL circuits, including lazy `iteC` with exact lazy counts.
Not discharged here: `progL` fails it at `leakCirc`
(`progL_not_exact_at_leakCirc`); the banked per-class codings
(`lazySelCode`, `rfindSelLeaf`, routed/index/prec selector
classes, bridgecoding_08-14) are selector constructions over
exact subcodes, not a single all-circuits family, and their
list-level strengthening (`ListExactAt` for arbitrary codings)
remains open per bridgecoding_14 (routedGen2 is count-exact but
list-inexact). Named hypothesis only; no inhabitation claimed. -/
def GAP_LAZY_GENERAL : Prop :=
  ∃ progG : Nat → CircReplay.Circ → OCode,
    ∀ (c : CircReplay.Circ) (O : Nat → Bool) (acode : Nat), ∃ F : Nat,
      OEvalnQ O F (progG acode c) 0
        = some ((if (CircReplay.evalC O (CircReplay.assign acode) c).1
            then 1 else 0),
          (CircReplay.evalC O (CircReplay.assign acode) c).2.1)

/-- `progL` does not witness `GAP_LAZY_GENERAL` (the all-circuits
exactness body fails at `leakCirc`). -/
theorem progL_not_lazy_general :
    ¬ ∀ (c : CircReplay.Circ) (O : Nat → Bool) (acode : Nat), ∃ F : Nat,
      OEvalnQ O F (CircReplay.progL acode c) 0
        = some ((if (CircReplay.evalC O (CircReplay.assign acode) c).1
            then 1 else 0),
          (CircReplay.evalC O (CircReplay.assign acode) c).2.1) := by
  intro h
  exact progL_not_exact_at_leakCirc (h CircReplay.leakCirc (fun _ => true) 0)

/-! ## 9. B0 on-image variant + concrete prog instance

`MinBridgeData` (section 2) requires the global retraction
`encode_decode : forall p, encode (decode p) = p`. The landed Nat
coding discharges only the forward direction globally
(`decode_encode`, bridgecoding_01) and the reverse direction
exactly on the range (`encode_decode_on_image`, bridgecoding_12);
global surjectivity for the prog coding is REFUTED sister-side
(prog heads are only `.zero`/`.comp`). So this section restates
the minimal bridge data with on-image B0 and proves that variant
fires (section 11), with B0 discharged for the concrete instance
below. The global form stays in section 2 unchanged. -/

/-- Minimal bridge data, on-image B0 variant: `decode_encode`
globally (forward retraction onto `Alg`), `encode_decode` only on
the range of `encode`. All other fields as `MinBridgeData`. -/
structure MinBridgeDataOnImage where
  Alg : Type
  encode : Alg → OCode × Nat
  decode : OCode × Nat → Alg
  /-- B0 forward: `decode` after `encode` is the identity. -/
  decode_encode : ∀ A, decode (encode A) = A
  /-- B0 reverse, on-image only: `encode` after `decode` is the
  identity on the range of `encode`. -/
  encode_decode_on_image : ∀ p, (∃ A, encode A = p) → encode (decode p) = p
  costO : (Alg → Bool) → Alg → Cost
  Qb : Cost → Bool
  iteFreeAlg : Alg → Prop
  /-- B1, ite-free sufficient-fuel form (as `MinBridgeData`). -/
  grounded_iteFree_sufficientFuel : ∀ (O : Alg → Bool) (A : Alg),
    iteFreeAlg A →
    ∃ (F : Nat) (code : OCode),
      costO O A = tmCost (fun n => O (decode (OCode.query, n)))
        F code (encode A).2
  /-- B3 checker field (as `MinBridgeData`). -/
  checker : CheckerOf Qb

/-- B3 into `TMConstructivePoly` for the on-image variant (same
proof as `tmConstructivePoly_min`). -/
theorem tmConstructivePoly_onImage (B : MinBridgeDataOnImage) (S : SlotData)
    (hQ : S.Qb = B.Qb) : TMConstructivePoly S := by
  obtain ⟨chk, p, hchk⟩ := B.checker
  refine ⟨chk, p, fun c => ?_⟩
  obtain ⟨out, q, heval, hiff⟩ := hchk c
  exact ⟨out, q, heval, by rw [hQ]; exact hiff⟩

/-- Concrete Alg-grade coding from the replayed Nat coding:
encode a circuit+assignment point as `(OCode.zero, pair of the
Nat code and the assignment code)`. -/
def algEncode (A : CircReplay.Circ × Nat) : OCode × Nat :=
  (OCode.zero, Nat.pair (CircReplay.encode A.1) A.2)

/-- Decoder for `algEncode` (ignores the code component). -/
def algDecode (p : OCode × Nat) : CircReplay.Circ × Nat :=
  (CircReplay.decode p.2.unpair.1, p.2.unpair.2)

/-- B0 forward DISCHARGED for the Nat coding
(`CircReplay.decode_encode`, bridgecoding_01 replay). -/
theorem algDecode_encode (A : CircReplay.Circ × Nat) :
    algDecode (algEncode A) = A := by
  obtain ⟨c, acode⟩ := A
  simp [algDecode, algEncode, Nat.unpair_pair, CircReplay.decode_encode]

/-- B0 reverse DISCHARGED on the range for the Nat coding
(bridgecoding_12 on-image form, via `algDecode_encode`). -/
theorem algEncode_decode_on_image (p : OCode × Nat)
    (h : ∃ A, algEncode A = p) : algEncode (algDecode p) = p := by
  obtain ⟨⟨c, acode⟩, rfl⟩ := h
  simp [algEncode, algDecode, Nat.unpair_pair, CircReplay.decode_encode]

/-- Concrete instance cost: fuel component above the coded input
(pair code) plus size, query component the lazy circuit queries
under the index oracle read off the Alg oracle at oracleLeaf
points. -/
def progInstanceCostO (O : (CircReplay.Circ × Nat) → Bool)
    (A : CircReplay.Circ × Nat) : Cost :=
  (Nat.pair (CircReplay.encode A.1) A.2 + CircReplay.sizeC A.1 + 1,
   CircReplay.queriesOf (fun n => O (CircReplay.Circ.oracleLeaf n, A.2))
     (CircReplay.assign A.2) A.1)

/-- B1 field for the concrete instance, DISCHARGED: the pump code
at the instance fuel evaluates under any transported oracle with
exactly the instance query count (replayed
`pump_tmCost_any_input`). This discharges the Alg-grade field as
stated; the substantive prog-grade sufficient-fuel discharge on
the ite-free fragment is `sufficientFuel_prog` above (sister
precedent: the prog discharge is at predicate grade). -/
theorem progInstance_grounded (O : (CircReplay.Circ × Nat) → Bool)
    (A : CircReplay.Circ × Nat) (_h : CircReplay.iteFree A.1 = true) :
    ∃ (F : Nat) (code : OCode),
      progInstanceCostO O A
        = tmCost (fun n => O (algDecode (OCode.query, n))) F code
          (algEncode A).2 := by
  have hle : Nat.pair (CircReplay.encode A.1) A.2 ≤
      Nat.pair (CircReplay.encode A.1) A.2 + CircReplay.sizeC A.1 := by
    omega
  refine ⟨Nat.pair (CircReplay.encode A.1) A.2 + CircReplay.sizeC A.1 + 1,
    pumpCode (CircReplay.queriesOf
      (fun n => O (CircReplay.Circ.oracleLeaf n, A.2))
      (CircReplay.assign A.2) A.1), ?_⟩
  show progInstanceCostO O A = _
  unfold progInstanceCostO
  exact (CircReplay.pump_tmCost_any_input _ _ _ _ hle).symm

/-- Concrete on-image bridge instance: B0 discharged above
(forward global, reverse on-image), B1 field discharged above,
B3 checker discharged in section 7 (`checkerOf_qBridge`). -/
def progMinBridgeOnImage : MinBridgeDataOnImage where
  Alg := CircReplay.Circ × Nat
  encode := algEncode
  decode := algDecode
  decode_encode := algDecode_encode
  encode_decode_on_image := algEncode_decode_on_image
  costO := progInstanceCostO
  Qb := qBridgeReplay
  iteFreeAlg := fun A => CircReplay.iteFree A.1 = true
  grounded_iteFree_sufficientFuel := progInstance_grounded
  checker := checkerOf_qBridge

/-! ## 10. Concrete slot instances at QbBridge

The three slot hypotheses of `bridge_equiv_conditional`, now
instantiated at `qBridgeReplay` (the bridgeCandidate form from
BridgeCandidateShadow, replayed fields): size slot, steps slot
(run-measured), consumed barrier slot. Universality at each beta
is the concrete queries-bound argument (false costs `(0, 1)` need
first component 0, impossible since size/steps are positive;
`(3, 6)` needs 6 queries within a beta-3 fiber, impossible since
queries are bounded by size resp. steps). -/

/-- Concrete size-beta slot at `QbBridge`. -/
def bridgeCandidateSize : CircBetaSlot where
  beta := fun p => CircReplay.sizeC p.1
  oracleCost := CircReplay.costSize
  Qb := qBridgeReplay
  f := (0, 1)
  cost_consistent := fun _ _ => rfl
  universalProofTM := by
    intro p
    show qBridgeReplay (CircReplay.costSize CircReplay.emptyO p) = true
    apply qBridgeReplay_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      have hpos := CircReplay.sizeC_pos p.1
      simp [CircReplay.costSize] at h1
      omega
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      have h2 := congrArg Prod.snd hcon
      simp [CircReplay.costSize] at h1 h2
      have hle := CircReplay.queries_le_size CircReplay.emptyO p.2 p.1
      omega
  hf_notQ := by simp [qBridgeReplay]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp

/-- Concrete run-measured steps slot at `QbBridge`. -/
def bridgeCandidateSteps : CircStepsSlotSat where
  oracleCost := CircReplay.costSteps
  Qb := qBridgeReplay
  cost_runmeasured := fun _ _ => rfl
  universalProofTM := by
    intro p
    show qBridgeReplay (CircReplay.costSteps CircReplay.emptyO p) = true
    apply qBridgeReplay_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      have hpos := CircReplay.steps_pos CircReplay.emptyO p.2 p.1
      simp [CircReplay.costSteps] at h1
      omega
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      have h2 := congrArg Prod.snd hcon
      simp [CircReplay.costSteps] at h1 h2
      have hle := CircReplay.queries_le_steps CircReplay.emptyO p.2 p.1
      omega

/-- Concrete consumed-beta barrier slot at `QbBridge`
(bridgeCandidate form): breaking witness at `(3, 6)`, bounded
violators at `N = 10`. -/
def bridgeCandidateConsumed : CircBetaBarrierSlot where
  beta := fun p => CircReplay.stepsOf CircReplay.emptyO p.2 p.1
  oracleCost := CircReplay.costCons
  Qb := qBridgeReplay
  f := (0, 1)
  cost_consistent := fun _ _ => rfl
  universalProofTM := by
    intro p
    show qBridgeReplay (CircReplay.costCons CircReplay.emptyO p) = true
    apply qBridgeReplay_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      have hpos := CircReplay.steps_pos CircReplay.emptyO p.2 p.1
      simp [CircReplay.costCons] at h1
      omega
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      have h2 := congrArg Prod.snd hcon
      simp [CircReplay.costCons] at h1 h2
      have hle := CircReplay.queries_le_steps CircReplay.emptyO p.2 p.1
      omega
  hf_notQ := by simp [qBridgeReplay]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  breakRel := by
    refine ⟨fun _ => true, (CircReplay.branchCirc, CircReplay.falseA), ?_⟩
    show qBridgeReplay (CircReplay.costCons (fun _ => true)
      (CircReplay.branchCirc, CircReplay.falseA)) = false
    have hcost : CircReplay.costCons (fun _ => true)
        (CircReplay.branchCirc, CircReplay.falseA) = (3, 6) :=
      Prod.ext CircReplay.branchCirc_empty_steps
        CircReplay.branchCirc_oracle_queries
    rw [hcost]
    simp [qBridgeReplay]
  boundedViolators := by
    refine ⟨10, fun c hc => ?_⟩
    apply qBridgeReplay_true_of_ne
    · intro hcon
      subst hcon
      simp [bits, actions] at hc
    · intro hcon
      subst hcon
      simp [bits, actions] at hc

/-! ## 11. Refired implications (loop_bridgeequiv_02)

`bridge_equiv_onImage_conditional` is `bridge_equiv_conditional`
with the on-image B0 variant. `bridge_equiv_prog_instance` fires
it at the concrete discharged instance and slots: the ONLY
remaining hypotheses are the Tier A decider hypothesis and the
named Tier A transfer field (B3a port pending; frontier-port
room scratch verdict loop_frontierport_01: direct import
infeasible at current v4.36.0 pins, shadow skeleton only). All
other skeleton hypotheses (B0 on-image, B1 ite-free field, B3
checker at both grades, the three slot satisfactions) are
discharged above. Scope label: P VS NP VERDICT item B4 discharge
progress, not the verdict itself. -/

/-- On-image B0 variant of `bridge_equiv_conditional`, same
conclusion conjunction (proof identical: components from slot
fields, transfer field, and B3 field). -/
theorem bridge_equiv_onImage_conditional {CircT : Type}
    {inputLenT : CircT → Nat} {evalSatT : CircT → Prop} {LangT : Type}
    {memNQuasiPT : LangT → Prop} {memACC0ThrT : LangT → Prop}
    (B : MinBridgeDataOnImage)
    (Ssize : CircBetaSlot)
    (hβsize : ∀ p, Ssize.beta p = CircReplay.sizeC p.1)
    (Ssteps : CircStepsSlotSat)
    (Scons : CircBetaBarrierSlot)
    (hβcons : ∀ p, Scons.beta p =
      CircReplay.stepsOf CircReplay.emptyO p.2 p.1)
    (htierA : AccThrDeciderHyp CircT inputLenT evalSatT)
    (htransfer : AccThrSepTransferHyp CircT inputLenT evalSatT LangT
      memNQuasiPT memACC0ThrT) :
    (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      Ssize.Qb (Ssize.oracleCost O p) = false)
    ∧ (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      Ssteps.Qb (Ssteps.oracleCost O p) = false)
    ∧ ConsumedForcedShape Scons
    ∧ SepACC0Thr LangT memNQuasiPT memACC0ThrT
    ∧ ∀ S : SlotData, S.Qb = B.Qb → TMConstructivePoly S :=
  ⟨size_no_barrier_of_slot Ssize hβsize,
   steps_no_barrier_of_slot Ssteps,
   consumed_forced_shape_of_slot Scons hβcons,
   sepACC0Thr_of_tierA htransfer htierA,
   fun S hQ => tmConstructivePoly_onImage B S hQ⟩

/-- REFIRED at the concrete discharged instance: B0 (on-image),
B1 ite-free field, B3 checker (both grades in section 7), and all
three slot satisfactions are discharged above. Remaining
hypotheses, exactly: `htierA` (Tier A decider hypothesis, B3a
port pending per loop_frontierport_01) and `htransfer` (named
Tier A transfer field). Conclusion: no barrier at size/steps
betas for the concrete QbBridge slots, forced finite shape at
the consumed beta, `SepACC0Thr` via the transfer field, and the
B3 consequence. CONDITIONAL-ON-FRONTIER-TIER-A; no unconditional
separation claimed. -/
theorem bridge_equiv_prog_instance {CircT : Type} {inputLenT : CircT → Nat}
    {evalSatT : CircT → Prop} {LangT : Type} {memNQuasiPT : LangT → Prop}
    {memACC0ThrT : LangT → Prop}
    (htierA : AccThrDeciderHyp CircT inputLenT evalSatT)
    (htransfer : AccThrSepTransferHyp CircT inputLenT evalSatT LangT
      memNQuasiPT memACC0ThrT) :
    (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSize.Qb (bridgeCandidateSize.oracleCost O p) = false)
    ∧ (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSteps.Qb (bridgeCandidateSteps.oracleCost O p) = false)
    ∧ ConsumedForcedShape bridgeCandidateConsumed
    ∧ SepACC0Thr LangT memNQuasiPT memACC0ThrT
    ∧ ∀ S : SlotData, S.Qb = progMinBridgeOnImage.Qb →
        TMConstructivePoly S :=
  bridge_equiv_onImage_conditional progMinBridgeOnImage
    bridgeCandidateSize (fun _ => rfl)
    bridgeCandidateSteps bridgeCandidateConsumed (fun _ => rfl)
    htierA htransfer

#print axioms sufficientFuel_prog
#print axioms b1_lazy_tmCost_at_leakZeroAt
#print axioms lazy_forced_shape_exact_iff
#print axioms progL_not_exact_at_leakCirc
#print axioms progL_not_lazy_general
#print axioms slotBridgeQb_Qb_rfl
#print axioms tmConstructivePoly_slotBridgeQb
#print axioms tm2ConstructivePoly_slotBridgeQb
#print axioms checkerOf_qBridge
#print axioms tm2CheckerOf_qBridge
#print axioms algDecode_encode
#print axioms algEncode_decode_on_image
#print axioms progInstance_grounded
#print axioms progMinBridgeOnImage
#print axioms bridgeCandidateSize
#print axioms bridgeCandidateSteps
#print axioms bridgeCandidateConsumed
#print axioms bridge_equiv_onImage_conditional
#print axioms bridge_equiv_prog_instance

/-! ## 12. B1 field update v2 (loop_bridgeequiv_03)

Discharge table incorporated from bridgecoding_14/15/16 (records
loop_bridgecoding_14.md, _15.md, _16.md; sister BridgeCodingShadow
read-only, landed state checked at loop start and again before
finishing):

- ite-free fragment: DISCHARGED (`sufficientFuel_prog`, section 8).
- Lazy per-class table (loop_14, `listExact_classification`
  completed loop_15): `lazySelCode` list-exact under ExactAt +
  TraceListEqAt subcodes; `choiceCode` triple form under selected
  subcode list hypotheses; `rfindSelLeaf` list-exact
  unconditionally; `precSelCode` iff cond false or
  `traceC y = []`; `indexSelCode` iff idx even or cond false or
  `traceC y = []`; `twoStageRfSel` iff cond TraceListEqAt and
  stage-2 stop ListExactInput (loop_15); `eagerSelCode` necessary
  conditions only (no sufficiency); `routedSelCode2`
  count-characterized with concrete list-level counterexample
  (trace `[0,0,0]` vs `traceC [0,1,1]`). Cited by name; the evalT
  machinery behind them is sister-side and not replayed here
  (section 8 note).
- Stage2Vanish (loop_15): `stage2Vanish_iff_traceUnionJoint`
  general iff via jointly redundant traced lists (no sensitivity
  hypothesis; joint redundancy minimal; naive per-index-flip and
  circuit-redundant union readings refuted both directions;
  sensitivity collapse recovers the loop_14 trace-subset iff).
  Cited by name, sister-side.
- Loop_16 (landed during the previous loop, commit 1ee562cb):
  content is redundancy completion + k-way exotic coding, NOT a
  `progAll` universal coding: `circuitRedundantIdx_decidable`,
  `xorPairCode_joint_not_individual` family (joint invariance
  neither implies nor is implied by per-index invariance),
  `listExactAt_iff_evalT` normalization for arbitrary codings,
  `indexSelKCode_listExactAt_iff` (mod-3 selection iff),
  `kWayCoding_listExactAt_iteC`, and
  `indexSelKCode_four_ne_parity` (compositional selector classes
  NOT exhaustive for arbitrary codings; selection by idx % (k+1)
  uniform in k, only k=2 proved).
- Remaining lazy-general shapes (loop_16 not-closed list, exact):
  general modulus k > 2 list iff (construction pattern uniform,
  twoStage branch assembly mod-3 specific in proof); decidability
  of stage-2 joint redundancy for concrete codes (Pi over
  oracles/fuels, no finite test); per-input (forall-oracle) forms
  of circuit redundancy; list-exactness packaging of `kWayCoding`
  at non-iteC nodes; `eagerSelCode` sufficiency; `routedGen2`
  list-level iff beyond the concrete counterexample.

- Universal coding attempt (loop_17, in flight at this loop's
  finish check): a `progAll` section (section 41) is present in
  the sister-live uncommitted BridgeCodingShadow tree with
  `progAll_listExactAt` (every circuit list-exact) and
  `progAll_exactAt` (count-level corollary), built from
  `lazySelCode` at iteC nodes over the prog kit. It has NOT
  landed at finish check (no commit, no loop_bridgecoding_17
  record; HEAD still loop_16 for this room), and its proof
  dependencies (section 33 evalT assembly lemmas) are not
  replayed here. So the count-level general lazy statement
  remains a named hypothesis, updated to V2 below with the
  mod-k uniformity shape companion; on landing, V2's first
  component is expected to be discharged by replaying section
  41 over the section 33 machinery. -/

/-- Pointwise exactness of a single code for a circuit at
sufficient fuel (replayed def shape from BridgeCodingShadow
`ExactAt`). -/
def ExactAtC (code : OCode) (O : Nat → Bool) (acode : Nat)
    (c : CircReplay.Circ) : Prop :=
  ∃ F : Nat, OEvalnQ O F code 0
    = some ((if (CircReplay.evalC O (CircReplay.assign acode) c).1
        then 1 else 0),
      (CircReplay.evalC O (CircReplay.assign acode) c).2.1)

/-- Remaining named hypothesis GAP_LAZY_GENERAL_V2 (count level):
the loop_bridgeequiv_02 `GAP_LAZY_GENERAL` (some all-circuits
exact coding family) plus mod-k uniformity: for every modulus
`k + 1` a coding family exact at sufficient fuel whenever the
whole-circuit index is `0` modulo `k + 1` (the loop_16 k-way
pattern, count-level form; list-level forms per class are the
sister-side shapes listed in the section 12 table). Named
hypothesis only; no inhabitation claimed, and `progL` does not
witness the first component (`progL_not_lazy_general`). -/
def GAP_LAZY_GENERAL_V2 : Prop :=
  GAP_LAZY_GENERAL ∧
  ∀ k : Nat, ∃ progK : Nat → Nat → CircReplay.Circ → OCode,
    ∀ (c : CircReplay.Circ) (O : Nat → Bool) (acode idx : Nat),
      idx % (k + 1) = 0 →
      ∃ F : Nat, OEvalnQ O F (progK acode idx c) 0
        = some ((if (CircReplay.evalC O (CircReplay.assign acode) c).1
            then 1 else 0),
          (CircReplay.evalC O (CircReplay.assign acode) c).2.1)

/-- V2 implies the loop_bridgeequiv_02 count-level hypothesis. -/
theorem gap_v2_imp_gap : GAP_LAZY_GENERAL_V2 → GAP_LAZY_GENERAL :=
  fun h => h.1

/-- `progL` does not witness even the count-level component
(restated `progL_not_lazy_general`; the mod-k component is
likewise not witnessed by `progL`, whose iteC arm is the eager
prec-shaped arm, not an index-selective family). -/
theorem progL_not_witness_gap_v2_count :
    ¬ ∀ (c : CircReplay.Circ) (O : Nat → Bool) (acode : Nat), ∃ F : Nat,
      OEvalnQ O F (CircReplay.progL acode c) 0
        = some ((if (CircReplay.evalC O (CircReplay.assign acode) c).1
            then 1 else 0),
          (CircReplay.evalC O (CircReplay.assign acode) c).2.1) :=
  progL_not_lazy_general

/-! ## 13. Tier A pin-set hypothesis form (loop_bridgeequiv_03)

Updated htierA statement per frontierport_01 (landed d511c444;
scratch A at this repo's v4.36.0 pins EXIT=1 after 339s on mixed
v4.37.0 transitive pins with cache-fetch failure; scratch B at
the v4.37.0 pin set EXIT=0, 8517 jobs, 3679.6s cold, ThrSAT built
and `#check` resolving `exists_accThrSAT_decider`). Exact pin set
of scratch B: toolchain leanprover/lean4:v4.37.0; no direct
mathlib require (mathlib v4.37.0 inherited transitively through
cslib, whose rev is 563b555c); path require on
cslib-frontier-latest at 4e305867. Scope of scratch B, stated
plainly: ThrSAT module ONLY (`exists_accThrSAT_decider`, the
`AccThrDeciderHyp` endpoint); `NQuasiPNotACC0Thr` was NOT built
in scratch B (its closure is the larger 1503-module one), and
SlotIIAtom/FormalPapers at v4.37.0 were not compiled there
(frontierlockstep_01 lockstep room not landed at check time).
So the decider field below is feasible-as-pin-set upstream and
still a named hypothesis in-repo until the scheduled lockstep
bump plus the clone binding are done; the transfer field
(htransfer, Williams-method simulation+hierarchy content) is
likewise still named (scratch B built neither the separation
endpoint nor any in-repo transfer). -/

/-- Tier A decider hypothesis in named pin-set form: the
`AccThrDeciderHyp` field, dischargeable in principle only at the
v4.37.0 lockstep pin set of section 13 (ThrSAT scope only). -/
structure TierAPinHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) where
  decider : AccThrDeciderHyp CircT inputLen evalSat

/-- Projection: the pin-set hypothesis gives the decider field. -/
theorem accThrDecider_of_tierAPin {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} (H : TierAPinHyp CircT inputLen evalSat) :
    AccThrDeciderHyp CircT inputLen evalSat :=
  H.decider

/-- REFIRED at v2: `bridge_equiv_prog_instance` with htierA in
pin-set form. Remaining hypotheses, exactly: `htierA`
(TierAPinHyp, v4.37.0 pin set, ThrSAT-only scope; B3a port
pending the lockstep bump) and `htransfer` (named Tier A
transfer field; separation endpoint not built in scratch B).
All other fields discharged as in loop_bridgeequiv_02, with the
B1 table updated per section 12. CONDITIONAL-ON-FRONTIER-TIER-A;
no unconditional separation claimed. -/
theorem bridge_equiv_prog_instance_v2 {CircT : Type}
    {inputLenT : CircT → Nat} {evalSatT : CircT → Prop} {LangT : Type}
    {memNQuasiPT : LangT → Prop} {memACC0ThrT : LangT → Prop}
    (htierA : TierAPinHyp CircT inputLenT evalSatT)
    (htransfer : AccThrSepTransferHyp CircT inputLenT evalSatT LangT
      memNQuasiPT memACC0ThrT) :
    (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSize.Qb (bridgeCandidateSize.oracleCost O p) = false)
    ∧ (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSteps.Qb (bridgeCandidateSteps.oracleCost O p) = false)
    ∧ ConsumedForcedShape bridgeCandidateConsumed
    ∧ SepACC0Thr LangT memNQuasiPT memACC0ThrT
    ∧ ∀ S : SlotData, S.Qb = progMinBridgeOnImage.Qb →
        TMConstructivePoly S :=
  bridge_equiv_prog_instance htierA.decider htransfer

/-! ## 14. Refired verdicts at the concrete slots (v2)

Per-verdict remaining hypotheses: NONE for the three concrete
slot statements below (beta identifications are `rfl` on the
concrete slot definitions; attainability gadgets replayed in
section 5). The conditional frontier content lives only in the
`SepACC0Thr` conjunct of `bridge_equiv_prog_instance_v2`
(section 13). Labels preserved: size/steps EMPTY-BY-TRANSFER,
consumed FORCED-SHAPE. -/

/-- Size verdict EMPTY-BY-TRANSFER, refired at the concrete
size slot. Remaining hypotheses: none. -/
theorem size_verdict_v2 :
    ¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSize.Qb (bridgeCandidateSize.oracleCost O p) = false :=
  size_no_barrier_of_slot bridgeCandidateSize (fun _ => rfl)

/-- Steps verdict EMPTY-BY-TRANSFER (run-measured form),
refired at the concrete steps slot. Remaining hypotheses: none
(frozen steps form is false sister-side and not used). -/
theorem steps_verdict_v2 :
    ¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSteps.Qb
        (bridgeCandidateSteps.oracleCost O p) = false :=
  steps_no_barrier_of_slot bridgeCandidateSteps

/-- Consumed verdict FORCED-SHAPE, refired at the concrete
barrier slot. Remaining hypotheses: none. -/
theorem consumed_verdict_v2 :
    ConsumedForcedShape bridgeCandidateConsumed :=
  consumed_forced_shape_of_slot bridgeCandidateConsumed (fun _ => rfl)

#print axioms gap_v2_imp_gap
#print axioms progL_not_witness_gap_v2_count
#print axioms accThrDecider_of_tierAPin
#print axioms bridge_equiv_prog_instance_v2
#print axioms size_verdict_v2
#print axioms steps_verdict_v2
#print axioms consumed_verdict_v2


/-! ### Appendix B (loop_bridgeequiv_04): progAll coding class
(loop_bridgecoding_17 section 41 def + loop_18 section 42
explicit-fuel helpers, replayed verbatim from committed
BridgeCodingShadow at HEAD 1ada2fc2; idCode_eval, yChoiceCode,
pickCode defs/evals, choiceCode, lazySelCode defs from
loop_09/11 sections there). The evalT-level theorem
progAll_evalT_at_fuelOf is NOT replayed; progAll_tmCost_at_fuelOf
below is proved at OEvalnQ grade following the section 42 fuel
bookkeeping. -/

namespace CircReplay

/-- Identity code evaluation (pair of projections). -/
theorem idCode_eval (O : Nat → Bool) (F : Nat) (hF : 1 ≤ F) (x : Nat)
    (hx : x ≤ F - 1) :
    OEvalnQ O F (.pair .left .right) x = some (x, 0) := by
  have h1 := OEvalnQ_pair_some O F hF .left .right x _ _ _ _
    hx (OEvalnQ_left_some O F hF x hx) (OEvalnQ_right_some O F hF x hx)
  simpa [Nat.pair_unpair] using h1
/-- Y-half choice: at input 0 runs `Y @ 0`; at input 1 returns
`(0, 0)` without evaluating `Y` (prec with query-free base). -/
def yChoiceCode (Y : OCode) : OCode :=
  .comp (.prec .zero (.comp Y .zero)) (.pair .zero notProg)
def pickCode (X : OCode) : OCode :=
  .comp (.prec (.pair .left .right) (.comp X .zero)) (.pair .left .right)

theorem pickCode_eval_pair0 {X : OCode} {O : Nat → Bool} {F r : Nat}
    (hF : 3 ≤ F) (hr : r ≤ F - 1) (hpair : Nat.pair r 0 ≤ F - 1) :
    OEvalnQ O F (pickCode X) (Nat.pair r 0) = some (r, 0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 3 := ⟨F - 3, by omega⟩
  have harr : OEvalnQ O (F' + 3) (.pair .left .right) (Nat.pair r 0)
      = some (Nat.pair r 0, 0) :=
    idCode_eval O _ (by omega) _ (by omega)
  have hprec : OEvalnQ O (F' + 3)
      (.prec (.pair .left .right) (.comp X .zero)) (Nat.pair r 0)
      = some (r, 0) := by
    have h1 := OEvalnQ_prec_zero_some O (F' + 2) (.pair .left .right)
      (.comp X .zero) r r 0 (by omega)
      (idCode_eval O _ (by omega) r (by omega))
    simpa using h1
  have hwhole := OEvalnQ_comp_some O (F' + 3) (by omega) _ _ _ _ _ _ _
    (by omega) (by omega) harr hprec
  simpa [pickCode] using hwhole

theorem pickCode_eval_pair1 {X : OCode} {O : Nat → Bool} {F r vx qx : Nat}
    (hF : 4 ≤ F) (hr : r ≤ F - 2) (hpair1 : Nat.pair r 1 ≤ F - 1)
    (hpair0 : Nat.pair r 0 ≤ F - 2)
    (hpairstep : Nat.pair r (Nat.pair 0 r) ≤ F - 1)
    (hX : OEvalnQ O F X 0 = some (vx, qx)) :
    OEvalnQ O F (pickCode X) (Nat.pair r 1) = some (vx, qx) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 4 := ⟨F - 4, by omega⟩
  have harr : OEvalnQ O (F' + 4) (.pair .left .right) (Nat.pair r 1)
      = some (Nat.pair r 1, 0) :=
    idCode_eval O _ (by omega) _ (by omega)
  have hprec : OEvalnQ O (F' + 4)
      (.prec (.pair .left .right) (.comp X .zero)) (Nat.pair r 1)
      = some (vx, 0 + 0 + qx) := by
    have hstep : OEvalnQ O (F' + 4) (.comp X .zero)
        (Nat.pair r (Nat.pair 0 r)) = some (vx, qx) := by
      have h1 := OEvalnQ_comp_some O (F' + 4) (by omega) X .zero
        (Nat.pair r (Nat.pair 0 r)) 0 vx 0 qx (by omega) (by omega)
        (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hX
      simpa using h1
    have hfin := OEvalnQ_prec_one_some O (F' + 2) (.pair .left .right)
      (.comp X .zero) r r 0 r 0 vx qx (by omega)
      (idCode_eval O _ (by omega) r (by omega))
      (OEvalnQ_prec_zero_some O (F' + 2) (.pair .left .right)
        (.comp X .zero) r r 0 (by omega)
        (idCode_eval O _ (by omega) r (by omega))) hstep
    exact hfin
  have hwhole := OEvalnQ_comp_some O (F' + 4) (by omega) _ _ _ _ _ _ _
    (by omega) (by omega) harr hprec
  simpa [pickCode] using hwhole
/-- Two-program lazy choice at input `inp ∈ {0, 1}`: runs exactly
the selected subcode at input 0, with exactly its query count. -/
def choiceCode (X Y : OCode) : OCode :=
  .comp (pickCode X) (.pair (yChoiceCode Y) (.pair .left .right))
/-- Lazy selector for one `iteC` node over arbitrary exact
subcodes: cond code feeding the two-program lazy choice. -/
def lazySelCode (cc X Y : OCode) : OCode :=
  .comp (choiceCode X Y) cc
/-- Universal structural coding of circuits. -/
def progAll (acode : Nat) : Circ → OCode
  | .constF => constNat 0
  | .constT => constNat 1
  | .input i => constNat (if assign acode i then 1 else 0)
  | .oracleLeaf k => .comp .query (constNat k)
  | .notC c => .comp notProg (progAll acode c)
  | .andC a b => .comp andProg
      (.pair (progAll acode a) (progAll acode b))
  | .orC a b => .comp orProg
      (.pair (progAll acode a) (progAll acode b))
  | .oracleOf c => .comp .query (progAll acode c)
  | .iteC cond x y => lazySelCode (progAll acode cond)
      (progAll acode x) (progAll acode y)
/-- Explicit recursive fuel for progAll (dial packaging). -/
def fuelOf : Circ → Nat
  | .constF => 2
  | .constT => 2
  | .input _ => 2
  | .oracleLeaf k => k + 2
  | .notC c => max (fuelOf c) 3
  | .andC a b => max (max (fuelOf a) (fuelOf b)) 25
  | .orC a b => max (max (fuelOf a) (fuelOf b)) 25
  | .oracleOf c => max (fuelOf c) 3
  | .iteC cond x y =>
      max (max (fuelOf cond) (fuelOf x)) (fuelOf y) + 50

/-- Every circuit has fuel at least 2. -/
theorem fuelOf_pos : ∀ c : Circ, 2 ≤ fuelOf c := by
  intro c
  cases c <;> simp only [fuelOf] <;> omega
/-- yChoiceCode at input 1 at explicit fuel >= 10. -/
theorem yChoiceCode_eval1_at {Y : OCode} {O : Nat → Bool} {F : Nat}
    (hF : 10 ≤ F) :
    OEvalnQ O F (yChoiceCode Y) 1 = some (0, 0) := by
  have h10 : OEvalnQ O 10 (yChoiceCode Y) 1 = some (0, 0) := by
    have hpair : OEvalnQ O 10 (.pair .zero notProg) 1
        = some (Nat.pair 0 0, 0) := by
      have h1 := OEvalnQ_pair_some O 10 (by omega) .zero notProg 1 0
        (1 - 1) 0 0 (by omega) (OEvalnQ_zero_some O _ (by omega) 1 (by omega))
        (notProg_eval O 10 1 (by omega) (by omega))
      simpa using h1
    have hprec : OEvalnQ O 10 (.prec .zero (.comp Y .zero))
        (Nat.pair 0 0) = some (0, 0) :=
      OEvalnQ_prec_zero_some O 9 .zero (.comp Y .zero) 0 0 0
        (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
    have hwhole := OEvalnQ_comp_some O 10 (by omega) _ _ 1 _ _ _ _
      (by omega) (by have e : Nat.pair 0 0 = 0 := rfl; omega) hpair hprec
    simpa [yChoiceCode] using hwhole
  exact OEvalnQ_mono 10 F hF _ 1 O _ h10

/-- choiceCode at stop 1 at explicit fuel. -/
theorem choiceCode_eval1_at {X Y : OCode} {O : Nat → Bool} {F vx qx : Nat}
    (hF : 10 ≤ F) (hX : OEvalnQ O F X 0 = some (vx, qx)) :
    OEvalnQ O F (choiceCode X Y) 1 = some (vx, qx) := by
  have hpair : OEvalnQ O F (.pair (yChoiceCode Y) (.pair .left .right)) 1
      = some (Nat.pair 0 1, 0 + 0) := by
    have hid1 : OEvalnQ O F (.pair .left .right) 1 = some (1, 0) :=
      idCode_eval O F (by omega) 1 (by omega)
    have h1 := OEvalnQ_pair_some O F (by omega) (yChoiceCode Y)
      (.pair .left .right) 1 0 1 0 0
      (by omega) (yChoiceCode_eval1_at hF) hid1
    simpa using h1
  have hpick : OEvalnQ O F (pickCode X) (Nat.pair 0 1) = some (vx, qx) :=
    pickCode_eval_pair1 (by omega) (by omega)
      (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      (by have e : Nat.pair 0 0 = 0 := rfl; omega)
      (by have e : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl; omega) hX
  have hwhole := OEvalnQ_comp_some O F (by omega) _ _ 1 _ _ _ _
    (by omega) (by have e : Nat.pair 0 1 = 1 := rfl; omega) hpair hpick
  simpa [choiceCode] using hwhole

/-- yChoiceCode at input 0 at explicit fuel (bit values). -/
theorem yChoiceCode_eval0_at {Y : OCode} {O : Nat → Bool} {F vy qy : Nat}
    (hF : 10 ≤ F) (hvy : vy ≤ 1)
    (hY : OEvalnQ O F Y 0 = some (vy, qy)) :
    OEvalnQ O F (yChoiceCode Y) 0 = some (vy, qy) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 10 := ⟨F - 10, by omega⟩
  have hpair : OEvalnQ O (F' + 10) (.pair .zero notProg) 0
      = some (Nat.pair 0 1, 0) := by
    have h1 := OEvalnQ_pair_some O (F' + 10) (by omega) .zero notProg 0 0
      (1 - 0) 0 0 (by omega) (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
      (notProg_eval O (F' + 10) 0 (by omega) (by omega))
    simpa using h1
  have hprec : OEvalnQ O (F' + 10) (.prec .zero (.comp Y .zero))
      (Nat.pair 0 1) = some (vy, 0 + 0 + qy) := by
    have hstep : OEvalnQ O (F' + 10) (.comp Y .zero)
        (Nat.pair 0 (Nat.pair 0 0)) = some (vy, qy) := by
      have epair : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl
      have h1 := OEvalnQ_comp_some O (F' + 10) (by omega) Y .zero
        (Nat.pair 0 (Nat.pair 0 0)) 0 vy 0 qy
        (by omega)
        (by omega) (OEvalnQ_zero_some O _ (by omega) _ (by omega)) hY
      simpa using h1
    have hfin := OEvalnQ_prec_one_some O (F' + 8) .zero (.comp Y .zero)
      0 0 0 0 0 vy qy
      (by have e : Nat.pair 0 1 = 1 := rfl; omega)
      (OEvalnQ_zero_some O _ (by omega) 0 (by omega))
      (OEvalnQ_prec_zero_some O (F' + 8) .zero (.comp Y .zero) 0 0 0
        (by have e : Nat.pair 0 0 = 0 := rfl; omega)
        (OEvalnQ_zero_some O _ (by omega) 0 (by omega))) hstep
    exact hfin
  have hwhole := OEvalnQ_comp_some O (F' + 10) (by omega) _ _ 0 _ _ _ _
    (by omega) (by have e : Nat.pair 0 1 = 1 := rfl; omega) hpair hprec
  simpa [yChoiceCode] using hwhole

/-- choiceCode at stop 0 at explicit fuel (bit values). -/
theorem choiceCode_eval0_at {X Y : OCode} {O : Nat → Bool} {F vy qy : Nat}
    (hF : 10 ≤ F) (hvy : vy ≤ 1)
    (hY : OEvalnQ O F Y 0 = some (vy, qy)) :
    OEvalnQ O F (choiceCode X Y) 0 = some (vy, qy) := by
  have hid0 : OEvalnQ O F (.pair .left .right) 0 = some (0, 0) :=
    idCode_eval O F (by omega) 0 (by omega)
  have hpair : OEvalnQ O F (.pair (yChoiceCode Y) (.pair .left .right)) 0
      = some (Nat.pair vy 0, qy + 0) := by
    have h1 := OEvalnQ_pair_some O F (by omega) (yChoiceCode Y)
      (.pair .left .right) 0 vy 0 qy 0
      (by omega) (yChoiceCode_eval0_at hF hvy hY) hid0
    simpa using h1
  have hpick : OEvalnQ O F (pickCode X) (Nat.pair vy 0) = some (vy, 0) := by
    have hple : Nat.pair vy 0 ≤ 3 :=
      pair_le_three_of_le_one vy 0 hvy (by norm_num)
    exact pickCode_eval_pair0 (r := vy) (by omega) (by omega) (by omega)
  have hple2 : Nat.pair vy 0 ≤ F - 1 := by
    have hple : Nat.pair vy 0 ≤ 3 :=
      pair_le_three_of_le_one vy 0 hvy (by norm_num)
    omega
  have hwhole := OEvalnQ_comp_some O F (by omega) _ _ 0 _ _ _ _
    (by omega) (by omega) hpair hpick
  simpa [choiceCode] using hwhole

/-- progAll OEvalnQ correctness at the explicit `fuelOf` fuel
(OEvalnQ-grade form of sister `progAll_evalT_at_fuelOf`,
loop_18 section 42; the evalT canonical-triple form is
sister-side and not replayed here). Induction mirroring
`prog_correct_iteFree` with `fuelOf` in place of the existential
maxima, iteC case via the explicit-fuel choice lemmas above. -/
theorem progAll_evalAt_fuelOf (acode : Nat) (O : Nat → Bool) :
    ∀ c : Circ, OEvalnQ O (fuelOf c) (progAll acode c) 0
      = some ((if (evalC O (assign acode) c).1 then 1 else 0),
          (evalC O (assign acode) c).2.1) := by
  intro c
  induction c with
  | constF =>
    show OEvalnQ O 2 (constNat 0) 0 = _
    rw [constNat_eval 0 2 O (by norm_num)]
    simp [evalC]
  | constT =>
    show OEvalnQ O 2 (constNat 1) 0 = _
    rw [constNat_eval 1 2 O (by norm_num)]
    simp [evalC]
  | input i =>
    show OEvalnQ O 2 (constNat (if assign acode i then 1 else 0)) 0 = _
    rw [constNat_eval _ 2 O (by cases assign acode i <;> simp)]
    by_cases h : assign acode i <;> simp [evalC, h]
  | oracleLeaf k =>
    show OEvalnQ O (k + 2) (.comp .query (constNat k)) 0 = _
    rw [OEvalnQ_comp_some O (k + 2) (by omega) .query (constNat k) 0 k _ 0 1
      (by omega) (by omega) (constNat_eval k (k + 2) O (by omega))
      (OEvalnQ_query_some O (k + 2) (by omega) k (by omega))]
    simp only [evalC]
    by_cases hk : O k <;> simp [hk]
  | notC c ih =>
    have hmono := OEvalnQ_mono (fuelOf c) (fuelOf (.notC c))
      (by simp only [fuelOf]; omega) _ 0 O _ ih
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have h3 : 3 ≤ fuelOf (.notC c) := by simp only [fuelOf]; omega
    show OEvalnQ O (fuelOf (.notC c)) (.comp notProg (progAll acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (notProg_eval O _ _ hvle h3)]
    simp only [evalC_notC]
    by_cases hv : (evalC O (assign acode) c).1 <;> simp [hv]
  | andC a b iha ihb =>
    have hFa : fuelOf a ≤ fuelOf (.andC a b) := by simp only [fuelOf]; omega
    have hFb : fuelOf b ≤ fuelOf (.andC a b) := by simp only [fuelOf]; omega
    have h25 : 25 ≤ fuelOf (.andC a b) := by simp only [fuelOf]; omega
    have hm1 := OEvalnQ_mono _ _ hFa _ 0 O _ iha
    have hm2 := OEvalnQ_mono _ _ hFb _ 0 O _ ihb
    have hvx : (if (evalC O (assign acode) a).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) a).1 <;> simp
    have hvy : (if (evalC O (assign acode) b).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) b).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) a).1 then 1 else 0)
        (if (evalC O (assign acode) b).1 then 1 else 0) ≤ 3 :=
      pair_le_three_of_le_one _ _ hvx hvy
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O (fuelOf (.andC a b))
      (.comp andProg (.pair (progAll acode a) (progAll acode b))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (andProg_eval O _ _ _ hvx hvy (by omega))]
    simp only [evalC_andC]
    by_cases hx : (evalC O (assign acode) a).1 <;>
      by_cases hy : (evalC O (assign acode) b).1 <;> simp [hx, hy]
  | orC a b iha ihb =>
    have hFa : fuelOf a ≤ fuelOf (.orC a b) := by simp only [fuelOf]; omega
    have hFb : fuelOf b ≤ fuelOf (.orC a b) := by simp only [fuelOf]; omega
    have h25 : 25 ≤ fuelOf (.orC a b) := by simp only [fuelOf]; omega
    have hm1 := OEvalnQ_mono _ _ hFa _ 0 O _ iha
    have hm2 := OEvalnQ_mono _ _ hFb _ 0 O _ ihb
    have hvx : (if (evalC O (assign acode) a).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) a).1 <;> simp
    have hvy : (if (evalC O (assign acode) b).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) b).1 <;> simp
    have hpairle : Nat.pair (if (evalC O (assign acode) a).1 then 1 else 0)
        (if (evalC O (assign acode) b).1 then 1 else 0) ≤ 3 :=
      pair_le_three_of_le_one _ _ hvx hvy
    have hpair := OEvalnQ_pair_some O _ (by omega) _ _ 0 _ _ _ _ (by omega)
      hm1 hm2
    show OEvalnQ O (fuelOf (.orC a b))
      (.comp orProg (.pair (progAll acode a) (progAll acode b))) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hpair (orProg_eval O _ _ _ hvx hvy (by omega))]
    simp only [evalC_orC]
    by_cases hx : (evalC O (assign acode) a).1 <;>
      by_cases hy : (evalC O (assign acode) b).1 <;> simp [hx, hy]
  | oracleOf c ih =>
    have hmono := OEvalnQ_mono (fuelOf c) (fuelOf (.oracleOf c))
      (by simp only [fuelOf]; omega) _ 0 O _ ih
    have hvle : (if (evalC O (assign acode) c).1 then 1 else 0) ≤ 1 := by
      cases (evalC O (assign acode) c).1 <;> simp
    have h3 : 3 ≤ fuelOf (.oracleOf c) := by simp only [fuelOf]; omega
    show OEvalnQ O (fuelOf (.oracleOf c)) (.comp .query (progAll acode c)) 0 = _
    rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
      hmono (OEvalnQ_query_some O _ (by omega) _ (by omega))]
    simp only [evalC_oracleOf]
    by_cases hc : (evalC O (assign acode) c).1 <;> simp [hc]
  | iteC cond x y ihc ihx ihy =>
    have hFc : fuelOf cond ≤ fuelOf (.iteC cond x y) := by
      simp only [fuelOf]; omega
    have hFx : fuelOf x ≤ fuelOf (.iteC cond x y) := by
      simp only [fuelOf]; omega
    have hFy : fuelOf y ≤ fuelOf (.iteC cond x y) := by
      simp only [fuelOf]; omega
    have h10 : 10 ≤ fuelOf (.iteC cond x y) := by simp only [fuelOf]; omega
    have hmc := OEvalnQ_mono _ _ hFc _ 0 O _ ihc
    have hmx := OEvalnQ_mono _ _ hFx _ 0 O _ ihx
    have hmy := OEvalnQ_mono _ _ hFy _ 0 O _ ihy
    show OEvalnQ O (fuelOf (.iteC cond x y))
      (.comp (choiceCode (progAll acode x) (progAll acode y))
        (progAll acode cond)) 0 = _
    by_cases hb : (evalC O (assign acode) cond).1
    · have hbit : (if (evalC O (assign acode) cond).1 then 1 else 0) = 1 := by
        simp [hb]
      rw [hbit] at hmc
      have hchoice := choiceCode_eval1_at (Y := progAll acode y) h10 hmx
      rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
        hmc hchoice]
      simp [evalC, hb]
    · have hbit : (if (evalC O (assign acode) cond).1 then 1 else 0) = 0 := by
        simp [hb]
      rw [hbit] at hmc
      have hvle : (if (evalC O (assign acode) y).1 then 1 else 0) ≤ 1 := by
        cases (evalC O (assign acode) y).1 <;> simp
      have hchoice := choiceCode_eval0_at (X := progAll acode x) h10 hvle hmy
      rw [OEvalnQ_comp_some O _ (by omega) _ _ _ _ _ _ _ (by omega) (by omega)
        hmc hchoice]
      simp [evalC, hb]

/-- tmCost form of progAll at the explicit fuelOf fuel, exact
sister statement (`progAll_tmCost_at_fuelOf`, loop_18 section 42);
proved here from the OEvalnQ form above. -/
theorem progAll_tmCost_at_fuelOf (acode : Nat) (O : Nat → Bool)
    (c : Circ) :
    tmCost O (fuelOf c) (progAll acode c) 0
      = (fuelOf c, (evalC O (assign acode) c).2.1) := by
  have h := progAll_evalAt_fuelOf acode O c
  unfold tmCost
  rw [h]

/-- B1-shaped slot for the progAll coding class, exact sister
structure (`ProgAllBridgeSlot`, loop_18 section 43): Circ-side
fuel clock `beta` plus the `tm_grounded` field in sufficient-fuel
form. NOT a BridgeData instance (no retraction/B2/B3/B4 fields;
frozen-beta obstruction unaffected). -/
structure ProgAllBridgeSlot (acode : Nat) where
  beta : Circ → Nat
  tm_grounded : ∀ (O : Nat → Bool) (c : Circ),
    tmCost O (beta c) (progAll acode c) 0
      = (beta c, (evalC O (assign acode) c).2.1)

/-- The progAll B1 slot at beta := fuelOf, exact sister instance. -/
def progAllBridgeSlot (acode : Nat) : ProgAllBridgeSlot acode where
  beta := fuelOf
  tm_grounded := fun O c => progAll_tmCost_at_fuelOf acode O c

/-- The slot clock is the explicit fuelOf clock (rfl). -/
theorem progAllBridgeSlot_beta (acode : Nat) (c : Circ) :
    (progAllBridgeSlot acode).beta c = fuelOf c := rfl

/-- B1 grounding for progAll-coded circuits at beta=fuelOf, for
arbitrary Circ (no iteElseFree/leakZeroAt restriction). -/
theorem progAllBridgeSlot_tm_grounded (acode : Nat) (O : Nat → Bool)
    (c : Circ) :
    tmCost O ((progAllBridgeSlot acode).beta c) (progAll acode c) 0
      = ((progAllBridgeSlot acode).beta c,
          (evalC O (assign acode) c).2.1) :=
  (progAllBridgeSlot acode).tm_grounded O c

end CircReplay

/-! ## 15. B1 field update v3 (loop_bridgeequiv_04)

Discharged now: ite-free fragment (`sufficientFuel_prog`), progL
on leakZeroAt points (`b1_lazy_tmCost_at_leakZeroAt`), and the
progAll class at beta=fuelOf (`CircReplay.progAll_tmCost_at_fuelOf`,
`CircReplay.ProgAllBridgeSlot`/`progAllBridgeSlot`,
loop_bridgecoding_17/18 landed). The progAll discharge is at
sufficient-fuel slot grade: NOT a BridgeData instance (no
retraction, B2/B3/B4, or RichPad status; frozen-beta obstruction
unaffected), inputs 0 only, beta varying over Circ.
`GAP_LAZY_GENERAL` (count-level all-circuits existence) is now
DISCHARGED by progAll (`gap_lazy_general_of_progAll` below).
Remaining named hypothesis GAP_LAZY_GENERAL_V3: the comp.2
remainder only, i.e. arbitrary-coding classification beyond the
progAll class - mod-k uniformity for every k (count level) and
fuel packaging (a beta clock with the tmCost identity) for
arbitrary exact codings, with the exact remaining shapes from
loop_18's not-closed list: minimal fuel (guards are safe
overestimates), fuelOf for non-progAll codings (progL/kWayCoding),
BridgeData-level instantiation for progAll (retraction, B2/B3/B4,
RichPad at beta=fuelOf), tmCost at inputs other than 0. -/

/-- `GAP_LAZY_GENERAL` DISCHARGED by progAll: the progAll family
is exact at fuel `fuelOf c` for every circuit (replayed
`progAll_evalAt_fuelOf`). -/
theorem gap_lazy_general_of_progAll : GAP_LAZY_GENERAL :=
  ⟨CircReplay.progAll, fun c O acode =>
    ⟨CircReplay.fuelOf c, CircReplay.progAll_evalAt_fuelOf acode O c⟩⟩

/-- Remaining named hypothesis GAP_LAZY_GENERAL_V3 (the
loop_bridgeequiv_03 V2 comp.2 remainder, restated): (1) mod-k
uniformity for every k at count level (arbitrary coding families
beyond the single progAll family), and (2) fuel packaging for
arbitrary exact codings (some Circ-side beta clock with the
tmCost identity at input 0). Named hypothesis only. -/
def GAP_LAZY_GENERAL_V3 : Prop :=
  (∀ k : Nat, ∃ progK : Nat → Nat → CircReplay.Circ → OCode,
    ∀ (c : CircReplay.Circ) (O : Nat → Bool) (acode idx : Nat),
      idx % (k + 1) = 0 →
      ∃ F : Nat, OEvalnQ O F (progK acode idx c) 0
        = some ((if (CircReplay.evalC O (CircReplay.assign acode) c).1
            then 1 else 0),
          (CircReplay.evalC O (CircReplay.assign acode) c).2.1))
  ∧ (∀ coding : Nat → CircReplay.Circ → OCode,
      (∀ (c : CircReplay.Circ) (O : Nat → Bool) (acode : Nat),
        ∃ F : Nat, OEvalnQ O F (coding acode c) 0
          = some ((if (CircReplay.evalC O (CircReplay.assign acode) c).1
              then 1 else 0),
            (CircReplay.evalC O (CircReplay.assign acode) c).2.1)) →
      ∃ beta : CircReplay.Circ → Nat,
        ∀ (c : CircReplay.Circ) (O : Nat → Bool) (acode : Nat),
          tmCost O (beta c) (coding acode c) 0
            = (beta c,
              (CircReplay.evalC O (CircReplay.assign acode) c).2.1))

/-- With progAll discharging the count-level component, V3 is
exactly the remainder of V2: GAP_LAZY_GENERAL_V3 implies
GAP_LAZY_GENERAL_V2 (comp.1 by progAll, comp.2 the shared mod-k
statement). -/
theorem gap_v2_of_progAll_and_v3 (h : GAP_LAZY_GENERAL_V3) :
    GAP_LAZY_GENERAL_V2 :=
  ⟨gap_lazy_general_of_progAll, h.1⟩

/-- B1 slot discharge summary at progAll grade: for every
assignment code the ProgAllBridgeSlot instance exists at
beta=fuelOf with the tm_grounded field (section 15 scope). -/
def progAll_b1_slot (acode : Nat) :
    CircReplay.ProgAllBridgeSlot acode :=
  CircReplay.progAllBridgeSlot acode

/-! ## 16. Tier A field update v3 (lockstep pin-set form)

`htierA` restated from loop_frontierlockstep_01 (1ada2fc2):
scratch SlotIIAtom EXIT=0 at v4.37.0 (6731 jobs, 0 error sites,
0 edits) and ThrCheck EXIT=0 (9705 jobs; BOTH
`exists_accThrSAT_decider` and `not_forall_NQuasiP_mem_ACC0Thr`
resolve in the merged graph mathlib b19a33db / cslib 563b555c /
PaperLib 7f255308; FormalPapers renamed to PaperLib at that rev,
one non-obvious bump edit). Scope stated exactly: pin set
scratch-verified for the SlotIIAtom + ThrSAT graph only; the
rest of lean/ at v4.37.0 is unmeasured, so no whole-repo build
is claimed. `LockstepBumpHyp` replayed from
FrontierLockstepShadow (fields slot437/thrOk fields by name:
`slot437`, `thrImportable437`, `formalPapers437`). `htransfer`
unchanged (named Tier A transfer field). -/

/-- Lockstep bump hypothesis, replayed from
FrontierLockstepShadow `LockstepBumpHyp` (fields `slot437`,
`thrImportable437`, `formalPapers437` over abstract outcome
predicates). -/
structure LockstepBumpHyp (slotOk thrOk fpOk : Prop) : Prop where
  slot437 : slotOk
  thrImportable437 : thrOk
  formalPapers437 : fpOk

/-- CONDITIONAL derivation: all three bump outcomes from the
named lockstep hypothesis (replayed `bump_feasible_of_hyp`). -/
theorem bump_feasible_of_hyp {slotOk thrOk fpOk : Prop}
    (H : LockstepBumpHyp slotOk thrOk fpOk) :
    slotOk ∧ thrOk ∧ fpOk :=
  ⟨H.slot437, H.thrImportable437, H.formalPapers437⟩

/-- Tier A decider hypothesis in v3 lockstep pin-set form: the
lockstep bump hypothesis (slotOk/thrOk/fpOk fields, scratch-
verified scope per section 16 header) plus the `AccThrDeciderHyp`
field. -/
structure TierAPinHypV3 (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  decider : AccThrDeciderHyp CircT inputLen evalSat

/-- Projection: the v3 pin-set hypothesis gives the decider field. -/
theorem accThrDecider_of_tierAPinV3 {CircT : Type}
    {inputLenT : CircT → Nat} {evalSatT : CircT → Prop}
    {slotOk thrOk fpOk : Prop}
    (H : TierAPinHypV3 CircT inputLenT evalSatT slotOk thrOk fpOk) :
    AccThrDeciderHyp CircT inputLenT evalSatT :=
  H.decider

/-- REFIRED at v3: `bridge_equiv_prog_instance` with htierA in
v3 lockstep pin-set form and the B1 table updated per section
15. Remaining hypotheses, exactly: `htierA` (TierAPinHypV3 over
abstract CircT/inputLenT/evalSatT and outcome predicates
slotOk/thrOk/fpOk; scratch-verified pin-set scope per section
16, whole-repo build unmeasured) and `htransfer` (named Tier A
transfer field, unchanged). CONDITIONAL-ON-FRONTIER-TIER-A
(lockstep pin-set form); no unconditional separation claimed. -/
theorem bridge_equiv_prog_instance_v3 {CircT : Type}
    {inputLenT : CircT → Nat} {evalSatT : CircT → Prop} {LangT : Type}
    {memNQuasiPT : LangT → Prop} {memACC0ThrT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    (htierA : TierAPinHypV3 CircT inputLenT evalSatT slotOk thrOk fpOk)
    (htransfer : AccThrSepTransferHyp CircT inputLenT evalSatT LangT
      memNQuasiPT memACC0ThrT) :
    (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSize.Qb (bridgeCandidateSize.oracleCost O p) = false)
    ∧ (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSteps.Qb (bridgeCandidateSteps.oracleCost O p) = false)
    ∧ ConsumedForcedShape bridgeCandidateConsumed
    ∧ SepACC0Thr LangT memNQuasiPT memACC0ThrT
    ∧ ∀ S : SlotData, S.Qb = progMinBridgeOnImage.Qb →
        TMConstructivePoly S :=
  bridge_equiv_prog_instance htierA.decider htransfer

/-! ## 17. Refired verdicts v3 (remaining hypotheses verified)

Verified by the kernel proofs below (each is the v2 theorem by
term): size/steps EMPTY-BY-TRANSFER and consumed FORCED-SHAPE at
the concrete slots have no remaining hypotheses. TC0 note
(loop_tc0_candidates_01, a567379d): round-1 candidate census
with kernel check NOT RUN there; its status is not upgraded
here and `Tc0OpenHyp` (sister FrontierTierShadow) is unchanged;
nothing below depends on it. -/

/-- Size verdict EMPTY-BY-TRANSFER v3. Remaining hypotheses: none. -/
theorem size_verdict_v3 :
    ¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSize.Qb (bridgeCandidateSize.oracleCost O p) = false :=
  size_verdict_v2

/-- Steps verdict EMPTY-BY-TRANSFER (run-measured) v3.
Remaining hypotheses: none. -/
theorem steps_verdict_v3 :
    ¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
      bridgeCandidateSteps.Qb
        (bridgeCandidateSteps.oracleCost O p) = false :=
  steps_verdict_v2

/-- Consumed verdict FORCED-SHAPE v3. Remaining hypotheses: none. -/
theorem consumed_verdict_v3 :
    ConsumedForcedShape bridgeCandidateConsumed :=
  consumed_verdict_v2

#print axioms CircReplay.progAll_evalAt_fuelOf
#print axioms CircReplay.progAll_tmCost_at_fuelOf
#print axioms CircReplay.progAllBridgeSlot
#print axioms CircReplay.progAllBridgeSlot_tm_grounded
#print axioms gap_lazy_general_of_progAll
#print axioms gap_v2_of_progAll_and_v3
#print axioms progAll_b1_slot
#print axioms bump_feasible_of_hyp
#print axioms accThrDecider_of_tierAPinV3
#print axioms bridge_equiv_prog_instance_v3
#print axioms size_verdict_v3
#print axioms steps_verdict_v3
#print axioms consumed_verdict_v3

/-! ## 18. Alignment replays: cast, predicate pair, hierarchy step

Replays (exact sister names, adapted to this file's constants)
from TransferT4BindShadow loop_02 section 6 (G1/G2/G4 discharged
forms) and TransferDecompShadow section 2
(`transfer_iff_hierarchyStep`). Dispositions for the final
instance: G1 (language cast) is the identity cast at
`LangT := Language Bool` (`surjective_id'`); G2 (predicate pair)
is `predPairIdHyp_rfl` at the clone lambda predicates with
`f := id` (`predPairIdHyp_clone` below, fields `rfl`); G4
(evalSat alignment) is `evalSatAlignHyp_rfl` at the guarded
conjunction, with v3's abstract `evalSatT` parameter instantiated
to `fun c => cloneGuard9 ε 0 c ∧ evalRaw9 1 c`
(`evalSatAlignHyp_clone` below; the mismatch was a parameter
choice, resolved by this instantiation and recorded here, not by
any definitional identification of distinct predicates). -/

/-- G1/G2 named fields (replayed TransferT4BindShadow
`PredPairIdHyp`): language cast `f`, clone coercion `coe`,
clone predicates `inNQP`/`cloneACC`, repo predicates. -/
structure PredPairIdHyp (LangT LangC : Type) (f : LangT → LangC)
    (coe : LangC → Set (List Bool)) (inNQP : Set (List Bool) → Prop)
    (cloneACC : LangC → Prop)
    (memNQuasiPT memACC0ThrT : LangT → Prop) where
  nqp_eq : memNQuasiPT = fun L => inNQP (coe (f L))
  acc_eq : memACC0ThrT = fun L => cloneACC (f L)

/-- G2 DISCHARGED conditional on `PredPairIdHyp` (replayed
`predPairIff_of_id`). -/
theorem predPairIff_of_id {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNQP : Set (List Bool) → Prop}
    {cloneACC : LangC → Prop} {memNQuasiPT memACC0ThrT : LangT → Prop}
    (H : PredPairIdHyp LangT LangC f coe inNQP cloneACC memNQuasiPT memACC0ThrT) :
    (∀ L : LangT, memNQuasiPT L ↔ inNQP (coe (f L))) ∧
      (∀ L : LangT, memACC0ThrT L ↔ cloneACC (f L)) := by
  refine ⟨fun L => ?_, fun L => ?_⟩
  · rw [H.nqp_eq]
  · rw [H.acc_eq]

/-- G1+G2 DISCHARGED conditional on cast surjectivity plus
`PredPairIdHyp` (replayed `sep_of_cast_of_predPairId`). -/
theorem sep_of_cast_of_predPairId {LangT LangC : Type} {f : LangT → LangC}
    (hf : Function.Surjective f)
    {coe : LangC → Set (List Bool)} {inNQP : Set (List Bool) → Prop}
    {cloneACC : LangC → Prop} {memNQuasiPT memACC0ThrT : LangT → Prop}
    (H : PredPairIdHyp LangT LangC f coe inNQP cloneACC memNQuasiPT memACC0ThrT)
    (hclone : ¬ ∀ L : LangC, inNQP (coe L) → cloneACC L) :
    SepACC0Thr LangT memNQuasiPT memACC0ThrT := by
  obtain ⟨hN, hA⟩ := predPairIff_of_id H
  intro hall
  apply hclone
  intro L hL
  obtain ⟨LT, rfl⟩ := hf L
  exact (hA LT).1 (hall LT ((hN LT).2 hL))

/-- G1 DISCHARGED at identity cast (replayed `surjective_id'`). -/
theorem surjective_id' {α : Type} : Function.Surjective (id : α → α) :=
  fun L => ⟨L, rfl⟩

/-- G2 DISCHARGED at lambda instantiation (replayed
`predPairIdHyp_rfl`: fields `rfl`). -/
theorem predPairIdHyp_rfl {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNQP : Set (List Bool) → Prop}
    {cloneACC : LangC → Prop} :
    PredPairIdHyp LangT LangC f coe inNQP cloneACC
      (fun L => inNQP (coe (f L))) (fun L => cloneACC (f L)) :=
  ⟨rfl, rfl⟩

/-- G4 residual alignment field (replayed `EvalSatAlignHyp`). -/
structure EvalSatAlignHyp (CircT : Type) (guarded evalSatRaw evalSatT : CircT → Prop) where
  align_iff : ∀ c : CircT, evalSatT c ↔ (guarded c ∧ evalSatRaw c)

/-- G4 alignment at the defining instantiation is `Iff.rfl`
(replayed `evalSatAlignHyp_rfl`). -/
theorem evalSatAlignHyp_rfl {CircT : Type} {guarded evalSatRaw : CircT → Prop} :
    EvalSatAlignHyp CircT guarded evalSatRaw
      (fun c => guarded c ∧ evalSatRaw c) :=
  ⟨fun _ => Iff.rfl⟩

/-- Decider transport along a satisfiability iff (replayed
`accThrDecider_transport_evalSat`, logic only). -/
theorem accThrDecider_transport_evalSat {CircT : Type} {inputLen : CircT → Nat}
    {evalSat evalSat' : CircT → Prop}
    (h : ∀ c : CircT, evalSat' c ↔ evalSat c)
    (H : AccThrDeciderHyp CircT inputLen evalSat) :
    AccThrDeciderHyp CircT inputLen evalSat' := by
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, hcorr, M, hruntime⟩ :=
    H.exists_decider
  exact ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T,
    fun c => (hcorr c).trans (h c).symm, M, hruntime⟩

/-- T4 hierarchy-step field (replayed TransferDecompShadow
`HierarchyStepHyp`). -/
structure HierarchyStepHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) where
  step : (∀ L : Lang, memNQuasiP L → memACC0Thr L) →
    AccThrDeciderHyp CircT inputLen evalSat → False

/-- T4 implies transfer (replayed `transfer_of_hierarchyStep`). -/
theorem transfer_of_hierarchyStep {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type} {memNQuasiP : Lang → Prop}
    {memACC0Thr : Lang → Prop}
    (H : HierarchyStepHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr) :
    AccThrSepTransferHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Transfer implies T4 (replayed `hierarchyStep_of_transfer`). -/
theorem hierarchyStep_of_transfer {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type} {memNQuasiP : Lang → Prop}
    {memACC0Thr : Lang → Prop}
    (H : AccThrSepTransferHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr) :
    HierarchyStepHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness (replayed `transfer_iff_hierarchyStep`): the
transfer field and the hierarchy step are inter-derivable. -/
theorem transfer_iff_hierarchyStep {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type} {memNQuasiP : Lang → Prop}
    {memACC0Thr : Lang → Prop} :
    Nonempty (AccThrSepTransferHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr) ↔
    Nonempty (HierarchyStepHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer H⟩, fun ⟨H⟩ => ⟨transfer_of_hierarchyStep H⟩⟩

/-- Predicate-identification iff transport at the clone
instantiation: the cast-composed predicate form (`f := id`,
clone coercion/predicates) and the direct clone lambda form are
the same proposition up to `id`/beta reduction. -/
theorem sepACC0Thr_cast_id_iff :
    SepACC0Thr (Language Bool)
        (fun L => (fun s : Set (List Bool) =>
          s ∈ Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
          ((id L : Language Bool) : Set (List Bool)))
        (fun L => (fun M : Language Bool =>
          M ∈ Cslib.Circuits.Boolean.ACC0Thr) (id L))
      ↔ SepACC0Thr (Language Bool)
        (fun L => (L : Set (List Bool)) ∈
          Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
        (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr) :=
  Iff.rfl

/-! ## 19. Post-bump binding block (clone imported, loop_05)

Minimal replay of TransferT4BindShadow loop_03 section 9
(post-bump execution at the v4.37.0 pins, 0514f07c), adapted to
this file's constants (`SepACC0Thr`, `AccThrDeciderHyp`,
`TierAPinHypV3`, `LockstepBumpHyp` above). The clone module is
now imported in-repo (bump 25de0394). Residual evalSatT form,
verbatim: `evalSatT = fun c => cloneGuard9 ε₀ 0 c ∧ evalRaw9 1 c`
where ε₀ is the witness from `exists_accThrSAT_decider 1 0`
(quantified in `tierAPinHypV3_postBump`, chosen in its proof);
v3's abstract `evalSatT` parameter is instantiated to exactly
this form in the final theorem. -/

/-- Clone circuit domain at output arity 1 (replayed `CircT9`). -/
abbrev CircT9 : Type := Σ n, Cslib.Circuits.Boolean.AccThrCircuit n 1

/-- Clone guard at depth bound `d` and exponent `ε` (replayed
`cloneGuard9`, ThrSAT:766-767 conjunction form). -/
def cloneGuard9 (ε : ℝ) (d : Nat) (c : CircT9) : Prop :=
  c.2.topDepth ≤ d ∧
    (((Cslib.Circuits.Boolean.encAccThrCircuit 1 c).length : ℝ) ≤
      (2 : ℝ) ^ ((c.1 : ℝ) ^ ε))

/-- Clone satisfiability at modulus `m` (replayed `evalRaw9`). -/
def evalRaw9 (m : Nat) (c : CircT9) : Prop :=
  ∃ x : Cslib.BitString c.1, c.2.eval m x 0 = true

/-- Dependent-guard decider shape (replayed
`GuardedDeciderShapeDep`): the guard may mention the existential
exponent ε (the clone's actual form). -/
structure GuardedDeciderShapeDep (CircT : Type) (inputLen : CircT → Nat)
    (guarded : ℝ → CircT → Prop) (evalSatRaw : CircT → Prop) where
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
      (∀ c, guarded ε c → (decideSAT c = true ↔ evalSatRaw c)) ∧
      ∃ M : Nat, ∀ c, guarded ε c →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

/-- Runtime bound nonnegativity (replayed `bound_nonnegT4`). -/
theorem bound_nonnegT4 (M : Nat) (x : ℝ) :
    0 ≤ (M : ℝ) * (2 : ℝ) ^ x + M := by
  have h1 : 0 ≤ (M : ℝ) * (2 : ℝ) ^ x :=
    mul_nonneg (Nat.cast_nonneg M) (Real.rpow_nonneg (by norm_num) x)
  have h2 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  linarith

/-- Dependent-guard junk extension (replayed
`accThrDecider_of_guardedDep`, same proof). -/
theorem accThrDecider_of_guardedDep {CircT : Type} {inputLen : CircT → Nat}
    {guarded : ℝ → CircT → Prop} {evalSatRaw : CircT → Prop}
    (H : GuardedDeciderShapeDep CircT inputLen guarded evalSatRaw) :
    ∃ ε : ℝ, Nonempty (AccThrDeciderHyp CircT inputLen
      (fun c => guarded ε c ∧ evalSatRaw c)) := by
  classical
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, hcorr, M, hruntime⟩ :=
    H.exists_decider
  refine ⟨ε, ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀,
    fun c => if guarded ε c then decideSAT c else false,
    fun c => if guarded ε c then T c else 0, ?_, M, ?_⟩⟩
  · intro c
    by_cases hg : guarded ε c
    · dsimp only
      rw [if_pos hg]
      exact (hcorr c hg).trans (and_iff_right hg).symm
    · dsimp only
      rw [if_neg hg]
      simp [hg]
  · intro c
    by_cases hg : guarded ε c
    · dsimp only
      rw [if_pos hg]
      exact hruntime c hg
    · dsimp only
      rw [if_neg hg, Nat.cast_zero]
      exact bound_nonnegT4 M _

/-- Clone decider as dependent guarded shape (replayed
`guardedShape9_of_clone`; the `ComputableInOWithOutput` field is
dropped, as sister-side). -/
theorem guardedShape9_of_clone (m d : Nat) :
    GuardedDeciderShapeDep CircT9 Sigma.fst (fun ε => cloneGuard9 ε d)
      (evalRaw9 m) := by
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, _S, _hcomp, hcorr, M, hruntime⟩ :=
    Cslib.Circuits.Boolean.SymAnd.exists_accThrSAT_decider m d
  refine ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, ?_, M, ?_⟩
  · intro c hg
    exact hcorr c hg.1 hg.2
  · intro c hg
    exact hruntime c hg.1 hg.2

/-- Decider field inhabited from the clone at any `(m, d)`
(replayed `decider9_of_clone`). -/
theorem decider9_of_clone (m d : Nat) :
    ∃ ε : ℝ, Nonempty (AccThrDeciderHyp CircT9 Sigma.fst
      (fun c => cloneGuard9 ε d c ∧ evalRaw9 m c)) :=
  accThrDecider_of_guardedDep (guardedShape9_of_clone m d)

/-- PIN BUNDLE INHABITATION (replayed `tierAPinHypV3_postBump`):
outcome propositions at `True` (proofs `trivial` because the
bump build discharged them; propositional content in the bump
record). Residual, exactly: `evalSatT = fun c => cloneGuard9 ε₀ 0 c ∧ evalRaw9 1 c`
with ε₀ the witness from `exists_accThrSAT_decider 1 0`. -/
theorem tierAPinHypV3_postBump :
    ∃ ε : ℝ, Nonempty (TierAPinHypV3 CircT9 Sigma.fst
      (fun c => cloneGuard9 ε 0 c ∧ evalRaw9 1 c) True True True) := by
  obtain ⟨ε, ⟨hd⟩⟩ := decider9_of_clone 1 0
  exact ⟨ε, ⟨⟨⟨trivial, trivial, trivial⟩, hd⟩⟩⟩

/-- Clone unconditional endpoint shape (replayed
`CloneSepUncond` defn + `cloneSepUncond9`): the imported clone
theorem at the clone lambda predicates. -/
theorem cloneSep_clone_postBump :
    ¬ ∀ L : Language Bool,
      (L : Set (List Bool)) ∈
        Cslib.Complexity.NQuasiP Cslib.Encoding.encBits →
      L ∈ Cslib.Circuits.Boolean.ACC0Thr :=
  Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr

/-- G2 at the clone instantiation: `PredPairIdHyp` by `rfl` fields
at `f := id`, clone coercion and predicates. -/
theorem predPairIdHyp_clone :
    PredPairIdHyp (Language Bool) (Language Bool) id
      (fun L => (L : Set (List Bool)))
      (fun s => s ∈ Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
      (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr)
      (fun L => (L : Set (List Bool)) ∈
        Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
      (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr) :=
  predPairIdHyp_rfl

/-- G4 at the clone instantiation: v3's `evalSatT` parameter
instantiated to the guarded conjunction; alignment is `Iff.rfl`
by definition (recorded parameter choice, section 18). -/
theorem evalSatAlignHyp_clone (ε : ℝ) :
    EvalSatAlignHyp CircT9 (cloneGuard9 ε 0) (evalRaw9 1)
      (fun c => cloneGuard9 ε 0 c ∧ evalRaw9 1 c) :=
  evalSatAlignHyp_rfl

/-- SepACC0Thr at the clone predicates, via G1+G2 transport
(`sep_of_cast_of_predPairId` at `surjective_id'` +
`predPairIdHyp_clone`) from the imported clone endpoint; this is
the `SepACC0Thr` conjunct form of `t4SepACC0Thr_postBump`
(sister proof via `sep_of_cloneSep_of_predIff` with `Iff.rfl`
predicate iff's; same statement). -/
theorem sepACC0Thr_clone_postBump :
    SepACC0Thr (Language Bool)
      (fun L => (L : Set (List Bool)) ∈
        Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
      (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr) :=
  sep_of_cast_of_predPairId surjective_id' predPairIdHyp_clone
    cloneSep_clone_postBump

/-- htransfer at the clone instantiation, built from
`sepACC0Thr_clone_postBump` via the hierarchy-step direction of
`transfer_iff_hierarchyStep`: the step is vacuous from the
proved separation (decider premise unused), transferred back by
`transfer_of_hierarchyStep`. -/
theorem accThrSepTransferHyp_clone_postBump (ε : ℝ) :
    AccThrSepTransferHyp CircT9 Sigma.fst
      (fun c => cloneGuard9 ε 0 c ∧ evalRaw9 1 c) (Language Bool)
      (fun L => (L : Set (List Bool)) ∈
        Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
      (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr) :=
  transfer_of_hierarchyStep
    ⟨fun hall _ => sepACC0Thr_clone_postBump hall⟩

/-! ## 20. Final instance (v4): no remaining hypotheses

`bridge_equiv_prog_instance_v3` fired at the post-bump
instantiation: `htierA := tierAPinHypV3_postBump` witness,
`htransfer := accThrSepTransferHyp_clone_postBump` (built via
`transfer_iff_hierarchyStep` direction above). The statement
quantifies the witness data inside the theorem, so it has zero
hypotheses. Alignment dispositions: G1 cast = id (surjective,
section 18); G2 predicate pair = rfl at clone lambdas
(predPairIdHyp_clone); G4 evalSat alignment = rfl at the
instantiated guarded conjunction (evalSatAlignHyp_clone), with
v3's abstract `evalSatT` recorded as instantiated to
`fun c => cloneGuard9 ε 0 c ∧ evalRaw9 1 c`. Scope labels
S1-S4 (synthesis doc): Tier A suffices for this chain (S1), B0
on-image suffices with no global coding required (S2), TC0
carried as Tc0OpenHyp sister-side (S3, untouched here),
GAP_LAZY_GENERAL_V3 optional-scope with no consumer in this
chain (S4). The synthesis flip itself is the synthesis room's
next loop; this theorem proves exactly its five conjuncts and
no P=NP/P!=NP claim beyond them. -/

/-- **FINAL INSTANCE** `bridge_equiv_prog_instance_v4`: the five
conjuncts of `bridge_equiv_prog_instance_v3` at the post-bump
clone instantiation, with the Tier A witness data existentially
bound in the statement. Zero hypotheses. -/
theorem bridge_equiv_prog_instance_v4 :
    ∃ (ε : ℝ) (htierA : TierAPinHypV3 CircT9 Sigma.fst
        (fun c => cloneGuard9 ε 0 c ∧ evalRaw9 1 c) True True True)
      (htransfer : AccThrSepTransferHyp CircT9 Sigma.fst
        (fun c => cloneGuard9 ε 0 c ∧ evalRaw9 1 c) (Language Bool)
        (fun L => (L : Set (List Bool)) ∈
          Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
        (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr)),
      (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
        bridgeCandidateSize.Qb (bridgeCandidateSize.oracleCost O p) = false)
      ∧ (¬ ∃ (O : Nat → Bool) (p : CircReplay.Obj),
        bridgeCandidateSteps.Qb
          (bridgeCandidateSteps.oracleCost O p) = false)
      ∧ ConsumedForcedShape bridgeCandidateConsumed
      ∧ SepACC0Thr (Language Bool)
          (fun L => (L : Set (List Bool)) ∈
            Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
          (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr)
      ∧ ∀ S : SlotData, S.Qb = progMinBridgeOnImage.Qb →
          TMConstructivePoly S := by
  obtain ⟨ε, ⟨hpin⟩⟩ := tierAPinHypV3_postBump
  exact ⟨ε, hpin, accThrSepTransferHyp_clone_postBump ε,
    bridge_equiv_prog_instance_v3 hpin
      (accThrSepTransferHyp_clone_postBump ε)⟩

#print axioms predPairIff_of_id
#print axioms sep_of_cast_of_predPairId
#print axioms surjective_id'
#print axioms predPairIdHyp_rfl
#print axioms evalSatAlignHyp_rfl
#print axioms accThrDecider_transport_evalSat
#print axioms transfer_iff_hierarchyStep
#print axioms sepACC0Thr_cast_id_iff
#print axioms accThrDecider_of_guardedDep
#print axioms guardedShape9_of_clone
#print axioms decider9_of_clone
#print axioms tierAPinHypV3_postBump
#print axioms cloneSep_clone_postBump
#print axioms predPairIdHyp_clone
#print axioms evalSatAlignHyp_clone
#print axioms sepACC0Thr_clone_postBump
#print axioms accThrSepTransferHyp_clone_postBump
#print axioms bridge_equiv_prog_instance_v4

end BridgeEquivShadow
