import SlotIIAtom

/-!
# B4 equivalence/implication skeleton (shadow only)

CONDITIONAL-ON-FRONTIER-TIER-A. No P=NP claim, no P!=NP claim, no
circuit lower bound, no unconditional separation claim anywhere in
this file. Every theorem is an implication whose hypotheses are
named fields/arguments (a minimal bridge-data bundle, concrete slot
satisfaction hypotheses, a Tier A decider hypothesis, and a named
transfer field); nothing here asserts that any concrete instantiation
satisfies those fields, and nothing here reproves an upstream
external theorem (clone decider, clone lower bound, Williams Thm 1.3).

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

end BridgeEquivShadow
