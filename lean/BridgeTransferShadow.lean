import SlotIIAtom

/-!
# Conditional bridge transfer (shadow only)

CONDITIONAL mathematics only. No P=NP claim, no P!=NP claim, no
circuit lower bound, no filler existence claim. Every theorem below
is an implication whose hypotheses are named fields of `BridgeData`
(or named hypotheses passed to the theorem); nothing here asserts
that any concrete instantiation satisfies those fields.

Question: if a concrete instantiation (sister room
`BridgeInstShadow.lean`, under invention in parallel; not landed at
the time of writing, so this file works from that room's task spec:
circuits as `Alg`, `costO` from circuit evaluation dynamics, `Qb` of
algorithmic-method shape, TM-BETA grade) is packaged as the abstract
data `BridgeData` below, do the clock-classification verdicts
(RichPad pump emptiness, code-only separation boundary, checker
constructivity) apply to it?

Answer, kernel-checked here, conditionally:

- (T1) `no_barrier_of_richPad`: if the bridge clock `beta` satisfies
  `RichPad beta` (replayed from `RichnessShadow.lean`, loop
  richness_01), then no concrete barrier instance exists over the
  bridge data: a breaking oracle witness at a concrete algorithm is
  empty-attained at the decode of a padded pump code in the same
  clock fiber, contradicting universality. This is the
  `schema_barrier_empty_of_rich` pattern of RichnessShadow,
  instantiated at bridge grade. CONDITIONAL on field B1
  (`tm_grounded`), B4-rich (`RichPad beta`), the coding retraction,
  and the universal/hf fields.
- (T2) `separated_shape`: if `beta` is code-only (`beta p = kappa
  p.1`) with `kappa` separated (replayed from `CodeClockShadow.lean`,
  loop codeclock_01), then attainability fails
  (`not_attainableBreakingClock_codeonly`), so the T1 transfer does
  NOT fire and no impossibility is transferred. What a concrete
  filler (bridge data plus bounded-violators and break hypotheses)
  must look like is derived instead: the `Qb` false set is finite
  (`finite_false_of_bounded`), every break-witness cost is bounded
  (`break_cost_lt_of_bounded`), and the separating gap point has a
  concrete oracle witness in `Alg` with no empty-oracle fiber
  witness in `Alg` (`gap_concrete`). CONDITIONAL on the named
  hypotheses; in particular the finite-false-set conclusion is from
  the bounded-violators hypothesis, which is a filler field, not a
  bridge field.
- (T3) `checker_transfer`: the B3 checker field (an unfolded
  `TMConstructivePoly` shape for this `Qb`) yields
  `TMConstructivePoly B.toSlotData`, and that is all it yields:
  "decidable in poly time in the instantiation's own terms" means
  exactly the `TMConstructivePoly` existential (an `OCode` checker,
  a polynomial fuel bound in `c.1 + c.2`, output `0` iff `Qb c`),
  with the same `Qb`. No complexity-class claim is made or
  implied. `checker_transfer_of_tm2` adds the TM2 variant,
  conditional on the named simulation hypothesis
  `TM2SimByOCode` for every machine, exactly as in SlotIIAtom
  section 27 (`TMConstructivePoly.of_tm2_of_sim`).

Bridge fields and their obligation labels
(field table for the instantiation room; see
`papers/loop_bridgetransfer_01.md` for the full list):

- B0 coding: `encode`, `decode`, `encode_decode` (retraction).
  Status for a circuit instantiation: OPEN (owed by sister room).
- B1 grounding, primary (TM-BETA form of `TMBetaSlot.tm_consistent_beta`,
  SlotIIAtom section 36): `tm_grounded`. Variant stated beside it:
  `BridgeData.TMGroundedConsumed` (consumed `costFun`/`evalB2` form,
  SlotIIAtom section 38, mirroring `ConsumedBetaSlot`). Status:
  OPEN for circuits; FALSE-FOR-CANDIDATE-CLASS for natural circuit
  size/steps readings if the sister room's cost is not tmCost-shaped
  (to be decided there; this file assumes neither).
- B2: `costA_bool`. Status: OPEN for circuits.
- B3: `checker` field (hypothesis-field, not assumed proved).
  Status: OPEN for circuits.
- B4: `status : RichPad beta ∨ separated code-only beta` (Prop
  field). Status: OPEN for the circuit-induced clock; the
  conditional analysis (size clock is code-only; steps/consumed
  clock is neither) is in the loop record.

Attribution: `RichPad`, `padPair` and the pad-pump tmCost lemma are
replayed from `RichnessShadow.lean` (not importable as a library);
`SeparatedClock` and the breaking-attainability boundary are
replayed from `CodeClockShadow.lean`; `pumpCode`, `codeSize`,
`tmCost`, `tmCost_mem`, `tmCost_zero`, `tmCost_guard`, `costFun`,
`TMConstructivePoly`, `TM2ConstructivePoly` are from
`SlotIIAtom.lean` (imported). Headline verdicts of the collapse and
squared-bound rooms (`loop_collapse_*`, `loop_sqbound_*`) are cited
in the record; their clocks enter here only through the generic
`RichPad`/`SeparatedClock` hypotheses, so no per-clock result is
duplicated. This file edits no sister file.
-/

namespace BridgeTransferShadow

open SlotIIAtom

/-! ## Replay block: padded pumps (RichnessShadow, attribution) -/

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

/-- RichPad, replayed verbatim in shape from RichnessShadow. -/
def RichPad (κ : OCode × Nat → Nat) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), 1 ≤ κ p →
    ∃ k x, x < κ p ∧ κ (padPair (pumpCode q') k, x) = κ p

/-! ## Replay block: code-only separation (CodeClockShadow, attribution) -/

/-- Separation for a code-only clock `κ : OCode → Nat`, replayed
from `CodeClockShadow.Separatedκ`. -/
def SeparatedClock (κ : OCode → Nat) : Prop :=
  ∃ (p : OCode) (q : Nat),
    (∃ O x, tmCost O (κ p) p x = (κ p, q))
    ∧ (∀ p' x, κ p' = κ p →
        tmCost (fun _ => false) (κ p') p' x ≠ (κ p, q))

/-- Clock-grade attainability vocabulary (RichnessShadow). -/
def EmptyAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x, κ (c, x) = K ∧ tmCost (fun _ => false) K c x = (K, q')

def OracleAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x O, κ (c, x) = K ∧ tmCost O K c x = (K, q')

def AttainableBreakingClock (κ : OCode × Nat → Nat) : Prop :=
  ∀ K q', OracleAttainsAt κ K q' → EmptyAttainsAt κ K q'

theorem not_attainableBreakingClock_codeonly {κ : OCode → Nat}
    (hS : SeparatedClock κ) :
    ¬ AttainableBreakingClock (fun p : OCode × Nat => κ p.1) := by
  obtain ⟨p, q, hor, hsep⟩ := hS
  intro hA
  obtain ⟨O, x0, horx⟩ := hor
  have hor' : OracleAttainsAt (fun p : OCode × Nat => κ p.1) (κ p) q :=
    ⟨p, x0, O, rfl, horx⟩
  obtain ⟨c, x, hκ, hcost⟩ := hA (κ p) q hor'
  have hκ' : κ c = κ p := hκ
  exact hsep c x hκ' (by rw [hκ']; exact hcost)

/-! ## Bridge data -/

/-- Abstract concrete instantiation data. CONDITIONAL: the fields
below are hypotheses a sister instantiation must supply; this
structure proves nothing about any particular `Alg`. A concrete
barrier instance over `BridgeData` is `ConcreteBarrier` below. -/
structure BridgeData where
  Alg : Type
  encode : Alg → OCode × Nat
  decode : OCode × Nat → Alg
  encode_decode : ∀ p, encode (decode p) = p
  costO : (Alg → Bool) → Alg → Cost
  costA : (Alg → Int) → Alg → Cost
  Qb : Cost → Bool
  f : Cost
  beta : OCode × Nat → Nat
  /-- B1, primary (TM-BETA form, SlotIIAtom section 36: the oracle
  seen by `tmCost` is the `Alg`-oracle transported along `decode`
  at query codes, the clock is `beta` at the coded pair). -/
  tm_grounded : ∀ (O : Alg → Bool) (A : Alg),
    costO O A = tmCost (fun n => O (decode (OCode.query, n)))
      (beta (encode A)) (encode A).1 (encode A).2
  /-- B2. -/
  costA_bool : ∀ (O : Alg → Bool) A,
    costA (fun a => if O a then (1 : Int) else 0) A = costO O A
  universal : ∀ A, Qb (costO (fun _ => false) A) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_algs : ∃ A B : Alg, A ≠ B
  cost_nonconstant : ∃ A B : Alg, costO (fun _ => false) A ≠ costO (fun _ => false) B
  /-- B3, hypothesis-field (unfolded `TMConstructivePoly` shape for
  this `Qb`; not assumed proved for any concrete instantiation). -/
  checker : ∃ (chk : OCode) (p : Polynomial Nat),
    ∀ c : Cost, ∃ (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q)
      ∧ (out = 0 ↔ Qb c = true)
  /-- B4, attainability status as a Prop field: rich, or code-only
  separated (with the witnessing code-only clock named). -/
  status : RichPad beta
    ∨ ∃ κ : OCode → Nat, (∀ p, beta p = κ p.1) ∧ SeparatedClock κ

namespace BridgeData

variable (B : BridgeData)

/-- B1 variant (consumed `costFun`/`evalB2` form, SlotIIAtom
section 38, mirroring `ConsumedBetaSlot.tm_consistent_consumed`).
Stated beside the primary `tm_grounded`; the transfer theorems
below use the primary form. A consumed-grounded bridge is a
different hypothesis, not a consequence of `tm_grounded`. -/
def TMGroundedConsumed : Prop :=
  ∀ (O : B.Alg → Bool) (A : B.Alg),
    B.costO O A = costFun (fun n => O (B.decode (OCode.query, n))) (B.encode A)

/-- The underlying `SlotData` of bridge data. -/
def toSlotData : SlotData where
  Alg := B.Alg
  cost := fun A => B.costO (fun _ => false) A
  Qb := B.Qb
  f := B.f
  universalProof := B.universal
  hf_notQ := B.hf_notQ
  hf_cheap := B.hf_cheap
  hf_nonzero := B.hf_nonzero
  two_algs := B.two_algs
  cost_nonconstant := B.cost_nonconstant

end BridgeData

/-- A concrete barrier instance over bridge data (breaking branch
only; the T1 emptiness is about this). -/
def ConcreteBarrier (B : BridgeData) : Prop :=
  ∃ (O : B.Alg → Bool) (A : B.Alg), B.Qb (B.costO O A) = false

/-- Bounded violators, as in `BarrierFree.boundedViolators`. -/
def BoundedViolators (B : BridgeData) : Prop :=
  ∃ N : Nat, ∀ c : Cost, N ≤ bits c + actions c → B.Qb c = true

/-! ## T1: RichPad transfer (attainability to emptiness) -/

/-- T1, CONDITIONAL on B1 (`tm_grounded`), the coding retraction,
the universal field, and B4-rich (`RichPad B.beta`): no concrete
barrier instance over this bridge data. The beta = 0 case is the
clock-0 case of RichnessShadow (every tmCost at fuel 0 is (0,0)). -/
theorem no_barrier_of_richPad (B : BridgeData) (hR : RichPad B.beta) :
    ¬ ConcreteBarrier B := by
  rintro ⟨O, A, hbreak⟩
  obtain ⟨q', hq'⟩ := tmCost_mem (fun n => O (B.decode (OCode.query, n)))
    (B.beta (B.encode A)) (B.encode A).1 (B.encode A).2
  have hcost : B.costO O A = (B.beta (B.encode A), q') := by
    rw [B.tm_grounded]; exact hq'
  by_cases h0 : B.beta (B.encode A) = 0
  · have hcost0 : B.costO O A = (0, 0) := by
      rw [B.tm_grounded, h0]; exact tmCost_zero _ _ _
    have hempty0 : B.costO (fun _ => false) A = (0, 0) := by
      rw [B.tm_grounded, h0]; exact tmCost_zero _ _ _
    have huniv := B.universal A
    rw [hempty0] at huniv
    rw [hcost0, huniv] at hbreak
    exact Bool.noConfusion hbreak
  · have h1 : 1 ≤ B.beta (B.encode A) := by omega
    obtain ⟨k, x, hx, hbeta⟩ := hR (B.encode A) q' h1
    have huniv := B.universal (B.decode (padPair (pumpCode q') k, x))
    have hemp : B.costO (fun _ => false)
        (B.decode (padPair (pumpCode q') k, x)) = (B.beta (B.encode A), q') := by
      rw [B.tm_grounded, B.encode_decode, hbeta]
      exact padPump_tmCost (fun _ => false) (B.beta (B.encode A)) q' k x h1 hx
    rw [hemp] at huniv
    rw [hcost, huniv] at hbreak
    exact Bool.noConfusion hbreak

/-! ## T2: separated code-only shape -/

/-- Finite false set from a bounded-violators hypothesis (a filler
field, passed in): every false cost has sum below the bound. -/
theorem finite_false_of_bounded (B : BridgeData) (hbound : BoundedViolators B) :
    {c : Cost | B.Qb c = false}.Finite := by
  obtain ⟨N, hN⟩ := hbound
  apply Set.Finite.subset (Finset.finite_toSet (Finset.range N ×ˢ Finset.range N))
  intro c hc
  have hfalse : B.Qb c = false := hc
  have hlt : c.1 + c.2 < N := by
    by_contra hge
    push_neg at hge
    have htrue := hN c hge
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  show c ∈ ↑(Finset.range N ×ˢ Finset.range N)
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨by omega, by omega⟩

/-- Every concrete break-witness cost is bounded, given the same
bounded-violators hypothesis. -/
theorem break_cost_lt_of_bounded (B : BridgeData) {N : Nat}
    (hN : ∀ c : Cost, N ≤ bits c + actions c → B.Qb c = true)
    (O : B.Alg → Bool) (A : B.Alg) (hbreak : B.Qb (B.costO O A) = false) :
    bits (B.costO O A) + actions (B.costO O A) < N := by
  by_contra hge
  push_neg at hge
  have htrue := hN (B.costO O A) hge
  rw [hbreak] at htrue
  exact Bool.false_ne_true htrue

/-- Gap transport: the separating point `(κ p, q)` is attained at a
concrete `Alg` element under a transported oracle, and by no
concrete element in the same clock fiber under the empty oracle.
CONDITIONAL on B1 and the coding retraction. -/
theorem gap_concrete (B : BridgeData) {κ : OCode → Nat} {p : OCode} {q : Nat}
    (hbeta : ∀ r, B.beta r = κ r.1)
    (hor : ∃ O x, tmCost O (κ p) p x = (κ p, q))
    (hnone : ∀ p' x, κ p' = κ p →
      tmCost (fun _ => false) (κ p') p' x ≠ (κ p, q)) :
    ∃ (O : B.Alg → Bool) (A : B.Alg),
      B.costO O A = (κ p, q)
      ∧ ∀ A', κ (B.encode A').1 = κ p →
          B.costO (fun _ => false) A' ≠ (κ p, q) := by
  obtain ⟨O0, x0, horx⟩ := hor
  refine ⟨fun A => O0 (B.encode A).2, B.decode (p, x0), ?_, ?_⟩
  · rw [B.tm_grounded, B.encode_decode]
    have horacle : (fun n => O0 (B.encode
        (B.decode (OCode.query, n))).2) = O0 := by
      funext n
      rw [B.encode_decode]
    rw [horacle, hbeta]
    exact horx
  · intro A' hfiber hcontra
    apply hnone (B.encode A').1 (B.encode A').2 hfiber
    rw [B.tm_grounded, hbeta] at hcontra
    exact hcontra

/-- T2 combined, CONDITIONAL on B1, the coding retraction, a
code-only separated clock, and the filler hypotheses
`BoundedViolators` + `ConcreteBarrier`: attainability fails (so T1
does not transfer, and no impossibility is concluded), the false
set is finite, break costs are bounded, and the gap point is
concretely witnessed with no empty fiber witness. -/
theorem separated_shape (B : BridgeData) {κ : OCode → Nat}
    (hbeta : ∀ r, B.beta r = κ r.1) (hsep : SeparatedClock κ)
    (hbound : BoundedViolators B) (hbreak : ConcreteBarrier B) :
    (¬ AttainableBreakingClock B.beta)
    ∧ {c : Cost | B.Qb c = false}.Finite
    ∧ (∃ N, (∀ c : Cost, N ≤ bits c + actions c → B.Qb c = true)
        ∧ ∀ (O : B.Alg → Bool) (A : B.Alg),
            B.Qb (B.costO O A) = false →
            bits (B.costO O A) + actions (B.costO O A) < N)
    ∧ ∃ p q, (∃ (O : B.Alg → Bool) (A : B.Alg), B.costO O A = (κ p, q))
        ∧ ∀ A', κ (B.encode A').1 = κ p →
            B.costO (fun _ => false) A' ≠ (κ p, q) := by
  obtain ⟨p, q, hor, hnone⟩ := hsep
  obtain ⟨N, hN⟩ := hbound
  have hbetaEq : B.beta = fun r : OCode × Nat => κ r.1 := funext hbeta
  refine ⟨?_, finite_false_of_bounded B ⟨N, hN⟩,
    ⟨N, hN, break_cost_lt_of_bounded B hN⟩, p, q, ?_, ?_⟩
  · rw [hbetaEq]
    exact not_attainableBreakingClock_codeonly ⟨p, q, hor, hnone⟩
  · obtain ⟨O, A, hcost, _⟩ := gap_concrete B hbeta hor hnone
    exact ⟨O, A, hcost⟩
  · intro A' hfiber
    obtain ⟨-, -, -, hgap⟩ := gap_concrete B hbeta hor hnone
    exact hgap A' hfiber

/-! ## T3: checker transfer, in its own terms -/

/-- T3, CONDITIONAL on the B3 checker field: `TMConstructivePoly`
of the underlying slot data. "In its own terms" means exactly this
existential, for this `Qb`, with fuel bounded by a polynomial in
`c.1 + c.2` under the empty oracle; no complexity-class claim. -/
theorem checker_transfer (B : BridgeData) :
    TMConstructivePoly B.toSlotData :=
  B.checker

/-- T3 corollary: the weaker `TMConstructive` of SlotIIAtom
section 19, same checker. -/
theorem checker_transfer_tmConstructive (B : BridgeData) :
    TMConstructive B.toSlotData :=
  TMConstructivePoly.toTMConstructive _ (checker_transfer B)

/-- T3, TM2 variant, CONDITIONAL on a `TM2ConstructivePoly` exhibit
for the underlying slot data plus the named simulation hypothesis
`hsim` (every TM2 machine simulated by an OCode checker; owed by
the simulation room in general, SlotIIAtom section 27). -/
theorem checker_transfer_of_tm2 (B : BridgeData)
    (hTM : TM2ConstructivePoly B.toSlotData)
    (hsim : ∀ (tm : Turing.BoolOracleFinTM2)
      (enc : Cost → List (tm.Γ tm.k₀)) (z : tm.Γ tm.k₁),
      TM2SimByOCode tm enc z) :
    TMConstructivePoly B.toSlotData :=
  TMConstructivePoly.of_tm2_of_sim _ hTM hsim

/-! ## Application to the landed circuit spectra (BridgeSpectraShadow)

`lean/BridgeInstShadow.lean` landed during this loop (after the
Spectra replay below was written) with aligned accounting: the
same `Circ`/`evalC` shape, lazy `iteC`, `Alg = Circ × Nat` with
assignment by `Nat.testBit`, frozen-empty `bridgeBeta`, and
`QbBridge` false exactly at `(0,1)` and `(3,6)`. Its B2
(`costA_bool`) is CONCRETE there (`algCostBridge_bool`, clamped
algebraic evaluator `AevalC`), and its B1 at TM grade is explicitly
NO-CONCRETE-CONTENT, named `GAP_CIRCUIT_TM_GROUNDING` (a
`Circ → OCode` coding preserving value/steps/queries is owed).
The machinery below is
therefore replayed from `BridgeSpectraShadow.lean` (not importable
as a library; sister file read only, not edited), with attribution
per theorem group, and the transfer theorems T1/T2 are fired over
it. If the sister instantiation datatype lands with different
eval/query/step accounting, the B-size and B-steps gadgets (which
use only always-evaluated gates) port verbatim per the Spectra
header, while the B-consumed witness must be rechecked there.

Discharge summary (details in `papers/loop_bridgetransfer_02.md`):
B1 size/consumed: PROVED by definition (`b1_size_grounded`,
`b1_consumed_grounded`); B1 steps frozen form: FALSE
(`b1_steps_not_frozen`, kernel counterexample at `branchCirc`).
B2: PROVED in the sister instantiation at Alg-oracle grade
(`BridgeInstShadow.algCostBridge_bool`); OPEN over the replayed
index-oracle objects here, where only the predicate
`CircCostABool` is stated (no algebraic evaluator is replayed from
Spectra). B3: CONDITIONAL on the
agreement lemma named at `checkerOf_table_agreement_missing`
below (sister finite-table checkers
`FiniteTableCheckerShadow.tmConstructivePoly_of_falseSet` and
`TM2TableShadow.tm2ConstructivePoly_of_table` are cited, not
imported). B4: size PROVED breaking-attainable and PROVED not
RichPadC (so literal T1 does not fire; the breaking-form emptiness
`size_no_barrier` is the fired substitute); consumed PROVED
separated and PROVED not RichPadC (T2 shape fired as
`consumed_forced_shape`); steps PROVED breaking-attainable in
run-measured form (`steps_no_barrier`).
-/

namespace CircApp

/-- Circuit datatype, replayed from BridgeSpectraShadow.lean. -/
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

def pumpCirc : Nat → Circ
  | 0 => .constF
  | q + 1 => oracleChain q

theorem pumpCirc_queries (O a : Nat → Bool) :
    ∀ q, queriesOf O a (pumpCirc q) = q := by
  intro q
  cases q with
  | zero => rfl
  | succ q => simp [pumpCirc, oracleChain_queries]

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

def costκ (κ : Obj → Nat) (O : Nat → Bool) (p : Obj) : Nat × Nat :=
  (κ p, queriesOf O p.2 p.1)

def AttainableκC (κ : Obj → Nat) : Prop :=
  ∀ (p : Obj) (q : Nat), ∃ p', κ p' = κ p
    ∧ queriesOf emptyO p'.2 p'.1 = q

def AttainableBreakingκC (κ : Obj → Nat) : Prop :=
  ∀ (p : Obj) (q : Nat),
    (∃ O, queriesOf O p.2 p.1 = q) →
    ∃ p', κ p' = κ p ∧ queriesOf emptyO p'.2 p'.1 = q

def SeparatedκC (κ : Obj → Nat) : Prop :=
  ∃ (p : Obj) (q : Nat),
    (∃ O, queriesOf O p.2 p.1 = q)
    ∧ (∀ p', κ p' = κ p → queriesOf emptyO p'.2 p'.1 ≠ q)

def SpectrumRichκC (κ : Obj → Nat) : Prop :=
  ∀ (c q : Nat), (∃ p, κ p = c) →
    ∃ p, κ p = c ∧ queriesOf emptyO p.2 p.1 = q

theorem not_attainable_of_separatedC {κ : Obj → Nat}
    (hS : SeparatedκC κ) : ¬ AttainableκC κ := by
  obtain ⟨p, q, _hor, hsep⟩ := hS
  intro hA
  obtain ⟨p', hκ, hcost⟩ := hA p q
  exact hsep p' hκ hcost

theorem not_attainableBreaking_of_separatedC {κ : Obj → Nat}
    (hS : SeparatedκC κ) : ¬ AttainableBreakingκC κ := by
  obtain ⟨p, q, hor, hsep⟩ := hS
  intro hA
  obtain ⟨p', hκ, hcost⟩ := hA p q hor
  exact hsep p' hκ hcost

theorem attainableBreaking_iff_not_separatedC {κ : Obj → Nat} :
    AttainableBreakingκC κ ↔ ¬ SeparatedκC κ := by
  classical
  constructor
  · intro hB hS
    exact not_attainableBreaking_of_separatedC hS hB
  · intro hnot p q hor
    by_cases hex : ∃ p', κ p' = κ p
        ∧ queriesOf emptyO p'.2 p'.1 = q
    · exact hex
    · exfalso
      apply hnot
      refine ⟨p, q, hor, ?_⟩
      intro p' hκ hcost
      exact hex ⟨p', hκ, hcost⟩

theorem spectrumRich_iff_attainableC {κ : Obj → Nat} :
    SpectrumRichκC κ ↔ AttainableκC κ := by
  constructor
  · intro hR p q
    obtain ⟨p', hκ, hcost⟩ := hR (κ p) q ⟨p, rfl⟩
    exact ⟨p', hκ, hcost⟩
  · intro hA c q ⟨p, hp⟩
    obtain ⟨p', hκ, hcost⟩ := hA p q
    refine ⟨p', by rw [hκ, hp], ?_⟩
    exact hcost

def RichPadC (κ : Obj → Nat) : Prop :=
  ∀ (p : Obj) (q : Nat), ∃ k a',
    κ (notChain k (pumpCirc q), a') = κ p

theorem richPadC_imp_attainableBreaking {κ : Obj → Nat}
    (hR : RichPadC κ) : AttainableBreakingκC κ := by
  intro p q _hor
  obtain ⟨k, a', hκ⟩ := hR p q
  refine ⟨(notChain k (pumpCirc q), a'), hκ, ?_⟩
  rw [notChain_queries, pumpCirc_queries]

def κsize (p : Obj) : Nat := sizeC p.1

theorem size_attainableBreaking : AttainableBreakingκC κsize := by
  intro p q hor
  obtain ⟨O, hO⟩ := hor
  have hq : q ≤ κsize p := by
    rw [← hO]
    exact queries_le_size O p.2 p.1
  have hK : 1 ≤ κsize p := sizeC_pos p.1
  obtain ⟨c', hsize, hq'⟩ := exists_empty_size_queries hK hq
  exact ⟨(c', falseA), hsize, hq'⟩

theorem size_not_separated : ¬ SeparatedκC κsize :=
  attainableBreaking_iff_not_separatedC.mp size_attainableBreaking

theorem size_not_spectrumRich : ¬ SpectrumRichκC κsize := by
  intro hR
  obtain ⟨p', hκ, hq⟩ := hR 1 2 ⟨(.constF, falseA), rfl⟩
  have hle := queries_le_size emptyO p'.2 p'.1
  rw [show κsize p' = sizeC p'.1 from rfl] at hκ
  omega

theorem size_not_attainable : ¬ AttainableκC κsize :=
  fun hA => size_not_spectrumRich (spectrumRich_iff_attainableC.mpr hA)

theorem size_not_richPadC : ¬ RichPadC κsize := by
  intro hR
  obtain ⟨k, a', hκ⟩ := hR (.constF, falseA) 2
  have h1 : sizeC (notChain k (pumpCirc 2)) ≥ 2 := by
    have hq := queries_le_size emptyO a' (notChain k (pumpCirc 2))
    rw [notChain_queries, pumpCirc_queries] at hq
    omega
  simp only [κsize] at hκ
  have hc1 : sizeC Circ.constF = 1 := rfl
  omega

def costSteps (O : Nat → Bool) (p : Obj) : Nat × Nat :=
  (stepsOf O p.2 p.1, queriesOf O p.2 p.1)

theorem steps_attainableBreaking :
    ∀ (p : Obj) (O : Nat → Bool), ∃ p',
      costSteps emptyO p' = costSteps O p := by
  intro p O
  have ht : 1 ≤ stepsOf O p.2 p.1 := steps_pos O p.2 p.1
  have hq : queriesOf O p.2 p.1 ≤ stepsOf O p.2 p.1 :=
    queries_le_steps O p.2 p.1
  obtain ⟨c', hsteps, hqueries⟩ := exists_empty_steps ht hq
  exact ⟨(c', falseA), Prod.ext hsteps hqueries⟩

def κcons (p : Obj) : Nat := stepsOf emptyO p.2 p.1

def branchCirc : Circ := .iteC (.oracleLeaf 0) (oracleChain 4) .constF

theorem branchCirc_empty_steps : stepsOf emptyO falseA branchCirc = 3 := by
  decide

theorem branchCirc_empty_queries : queriesOf emptyO falseA branchCirc = 1 := by
  decide

theorem branchCirc_oracle_queries :
    queriesOf (fun _ => true) falseA branchCirc = 6 := by
  decide

theorem branchCirc_oracle_steps :
    stepsOf (fun _ => true) falseA branchCirc = 7 := by
  decide

theorem consumed_separated : SeparatedκC κcons := by
  refine ⟨(branchCirc, falseA), 6, ?_, ?_⟩
  · exact ⟨fun _ => true, branchCirc_oracle_queries⟩
  · intro p' hκ hq
    have hle : queriesOf emptyO p'.2 p'.1 ≤ stepsOf emptyO p'.2 p'.1 :=
      queries_le_steps emptyO p'.2 p'.1
    have hκ3 : κcons p' = 3 := by
      rw [hκ]
      exact branchCirc_empty_steps
    rw [hq] at hle
    simp only [κcons] at hκ3
    omega

theorem consumed_not_attainableBreaking :
    ¬ AttainableBreakingκC κcons :=
  not_attainableBreaking_of_separatedC consumed_separated

theorem consumed_not_attainable : ¬ AttainableκC κcons :=
  not_attainable_of_separatedC consumed_separated

theorem consumed_not_spectrumRich : ¬ SpectrumRichκC κcons :=
  fun hR => consumed_not_attainable (spectrumRich_iff_attainableC.mp hR)

theorem consumed_not_richPadC : ¬ RichPadC κcons := by
  intro hR
  exact consumed_not_attainableBreaking
    (richPadC_imp_attainableBreaking hR)

end CircApp

/-! ## B1-B4 discharge over the replayed circuit objects -/

open CircApp in
/-- B1 (size), PROVED by definition: the size-clock cost is in
frozen TM-BETA shape `(beta p, queries)`. -/
theorem b1_size_grounded : ∀ (O : Nat → Bool) (p : CircApp.Obj),
    CircApp.costκ CircApp.κsize O p
      = (CircApp.κsize p, CircApp.queriesOf O p.2 p.1) :=
  fun _ _ => rfl

/-- B1 (consumed), PROVED by definition in frozen-empty shape. -/
theorem b1_consumed_grounded : ∀ (O : Nat → Bool) (p : CircApp.Obj),
    CircApp.costκ CircApp.κcons O p
      = (CircApp.κcons p, CircApp.queriesOf O p.2 p.1) :=
  fun _ _ => rfl

/-- B1 (steps), FALSE for the frozen form: no `beta` makes the
run-measured steps cost frozen, kernel counterexample at
`branchCirc` (empty steps 3, always-true steps 7, same object). -/
theorem b1_steps_not_frozen :
    ¬ ∃ β : CircApp.Obj → Nat, ∀ (O : Nat → Bool) (p : CircApp.Obj),
      CircApp.costSteps O p = (β p, CircApp.queriesOf O p.2 p.1) := by
  rintro ⟨β, hβ⟩
  have h1 := congrArg Prod.fst (hβ CircApp.emptyO (CircApp.branchCirc, CircApp.falseA))
  have h2 := congrArg Prod.fst (hβ (fun _ => true) (CircApp.branchCirc, CircApp.falseA))
  simp only [CircApp.costSteps] at h1 h2
  rw [CircApp.branchCirc_empty_steps] at h1
  rw [CircApp.branchCirc_oracle_steps] at h2
  omega

/-- B2 predicate over the replayed index-oracle objects (no
algebraic Circ evaluator is replayed from BridgeSpectraShadow;
the Alg-oracle B2 is PROVED in BridgeInstShadow as
`algCostBridge_bool`, cited in the record). This is the exact
shape a sister algebraic evaluator over these objects would have
to satisfy. -/
def CircCostABool (β : CircApp.Obj → Nat)
    (costA : (CircApp.Obj → Int) → CircApp.Obj → Cost) : Prop :=
  ∀ (O : CircApp.Obj → Bool) (p : CircApp.Obj),
    costA (fun a => if O a then (1 : Int) else 0) p
      = CircApp.costκ β (fun _ => false) p

/-- B3 shape in the instantiation's own terms (same existential as
the `BridgeData.checker` field, for an arbitrary `Qb`). -/
def CheckerOf (Qb : Cost → Bool) : Prop :=
  ∃ (chk : OCode) (p : Polynomial Nat),
    ∀ c : Cost, ∃ (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q)
      ∧ (out = 0 ↔ Qb c = true)

/-- B3 transfer across a pointwise `Qb` agreement. -/
theorem checkerOf_congr {Qb₁ Qb₂ : Cost → Bool}
    (h : ∀ c, Qb₁ c = Qb₂ c) (hc : CheckerOf Qb₁) : CheckerOf Qb₂ := by
  obtain ⟨chk, p, hchk⟩ := hc
  refine ⟨chk, p, fun c => ?_⟩
  obtain ⟨out, q, heval, hiff⟩ := hchk c
  exact ⟨out, q, heval, by rw [h c] at hiff; exact hiff⟩

/-- B3 into `TMConstructivePoly` for a carrier slot with this `Qb`. -/
theorem tmConstructivePoly_of_checkerOf (S : SlotData)
    (h : CheckerOf S.Qb) : TMConstructivePoly S := by
  obtain ⟨chk, p, hchk⟩ := h
  exact ⟨chk, p, hchk⟩

/-- Finite false set for an arbitrary `Qb` with a bounded-violators
bound (generic form of `finite_false_of_bounded`). -/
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

/-! ## Fired verdicts -/

/-- EMPTY-BY-TRANSFER (size, breaking form): under the named
universality hypothesis over empty size-clock costs, no breaking
oracle witness exists. NOTE: `RichPadC κsize` is FALSE
(`CircApp.size_not_richPadC`), so literal T1 does not fire; the
discharged substitute hypothesis is breaking attainability
(`CircApp.size_attainableBreaking`, via `queries_le_size`). -/
theorem size_no_barrier (Qb : Cost → Bool)
    (huniv : ∀ p, Qb (CircApp.costκ CircApp.κsize CircApp.emptyO p) = true) :
    ¬ ∃ (O : Nat → Bool) (p : CircApp.Obj),
      Qb (CircApp.costκ CircApp.κsize O p) = false := by
  rintro ⟨O, p, hb⟩
  have hq : CircApp.queriesOf O p.2 p.1 ≤ CircApp.κsize p :=
    CircApp.queries_le_size O p.2 p.1
  have hK : 1 ≤ CircApp.κsize p := CircApp.sizeC_pos p.1
  obtain ⟨c', hsize, hq'⟩ :=
    CircApp.exists_empty_size_queries (K := CircApp.κsize p)
      (q := CircApp.queriesOf O p.2 p.1) hK hq
  have huniv' := huniv (c', CircApp.falseA)
  have hcost : CircApp.costκ CircApp.κsize CircApp.emptyO (c', CircApp.falseA)
      = CircApp.costκ CircApp.κsize O p :=
    Prod.ext hsize hq'
  rw [hcost] at huniv'
  rw [hb] at huniv'
  exact Bool.false_ne_true huniv'

/-- EMPTY-BY-TRANSFER (steps, run-measured form): under the named
universality hypothesis over empty steps costs, no breaking oracle
witness exists. The frozen-beta B1 hypothesis is FALSE here
(`b1_steps_not_frozen`); the discharged substitute is the
run-measured attainability derivation
`CircApp.steps_attainableBreaking`. -/
theorem steps_no_barrier (Qb : Cost → Bool)
    (huniv : ∀ p, Qb (CircApp.costSteps CircApp.emptyO p) = true) :
    ¬ ∃ (O : Nat → Bool) (p : CircApp.Obj),
      Qb (CircApp.costSteps O p) = false := by
  rintro ⟨O, p, hb⟩
  obtain ⟨p', hp'⟩ := CircApp.steps_attainableBreaking p O
  have huniv' := huniv p'
  rw [hp'] at huniv'
  rw [hb] at huniv'
  exact Bool.false_ne_true huniv'

/-- FORCED-SHAPE (consumed): under the named filler hypotheses
(universality at the empty oracle, cheap violator `f`,
bounded violators, one breaking witness), any concrete consumed
filler has a finite `Qb` false set, break-witness costs below the
bound, the cheap violator `f`, and the concrete gap point `(3,6)`
oracle-attained at `branchCirc` with no empty witness in the
`κcons`-fiber over `3`. This is the T2 shape conclusion fired over
the replayed circuit objects; no emptiness is concluded. -/
theorem consumed_forced_shape (Qb : Cost → Bool) (f : Cost)
    (hf_notQ : Qb f = false) (hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1)
    (hbound : ∃ N, ∀ c : Cost, N ≤ bits c + actions c → Qb c = true)
    (hbreak : ∃ (O : Nat → Bool) (p : CircApp.Obj),
      Qb (CircApp.costκ CircApp.κcons O p) = false) :
    {c : Cost | Qb c = false}.Finite
    ∧ (∃ (O : Nat → Bool) (p : CircApp.Obj),
        CircApp.costκ CircApp.κcons O p = (3, 6))
    ∧ (∀ p', CircApp.κcons p' = 3 →
        CircApp.costκ CircApp.κcons CircApp.emptyO p' ≠ (3, 6))
    ∧ Qb f = false ∧ bits f ≤ 1 ∧ actions f ≤ 1
    ∧ ∃ N, ∀ (O : Nat → Bool) (p : CircApp.Obj),
        Qb (CircApp.costκ CircApp.κcons O p) = false →
        bits (CircApp.costκ CircApp.κcons O p)
          + actions (CircApp.costκ CircApp.κcons O p) < N := by
  obtain ⟨N, hN⟩ := hbound
  refine ⟨finite_false_generic Qb hN, ?_, ?_, hf_notQ, hf_cheap.1, hf_cheap.2,
    N, ?_⟩
  · exact ⟨fun _ => true, (CircApp.branchCirc, CircApp.falseA),
      Prod.ext CircApp.branchCirc_empty_steps
        CircApp.branchCirc_oracle_queries⟩
  · intro p' hκ hcontra
    have hle := CircApp.queries_le_steps CircApp.emptyO p'.2 p'.1
    have hq : CircApp.queriesOf CircApp.emptyO p'.2 p'.1 = 6 :=
      congrArg Prod.snd hcontra
    simp only [CircApp.κcons] at hκ
    omega
  · intro O p hb
    by_contra hge
    push_neg at hge
    have htrue := hN (CircApp.costκ CircApp.κcons O p) hge
    rw [hb] at htrue
    exact Bool.false_ne_true htrue

/-- The sister `QbBridge` shape replayed (BridgeInstShadow:
false exactly at `(0,1)` and `(3,6)`). -/
def qBridge : Cost → Bool := fun c => !(c = (0, 1) || c = (3, 6))

/-- B3 agreement lemma for the replayed shape, EXACT form owed at
the sister file: `∀ c, qBridge c = false ↔ c ∈ [(0,1),(3,6)]`.
With this agreement, `FiniteTableCheckerShadow`'s
`tmConstructivePoly_of_falseSet_bool` (OCode grade) and
`TM2TableShadow`'s reject-table theorem (TM2 grade) discharge B3
for any carrier slot with this `Qb`; those files are cited, not
imported, so the discharge is CONDITIONAL here on those named
sister theorems plus definitional identity with `QbBridge`. -/
theorem qBridge_false_iff : ∀ c : Cost,
    qBridge c = false ↔ c ∈ [(0, 1), (3, 6)] := by
  intro c
  by_cases h1 : c = (0, 1)
  · subst h1; simp [qBridge]
  · by_cases h3 : c = (3, 6)
    · subst h3; simp [qBridge]
    · simp [qBridge, h1, h3]

/-- B3 agreement in iff form for the false-set checker route. -/
theorem qBridge_true_iff_not_mem : ∀ c : Cost,
    (qBridge c = true ↔ c ∉ [(0, 1), (3, 6)]) := by
  intro c
  constructor
  · intro htrue hmem
    have hfalse : qBridge c = false := (qBridge_false_iff c).mpr hmem
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  · intro hnot
    by_cases h : qBridge c = false
    · exact absurd ((qBridge_false_iff c).mp h) hnot
    · cases hq : qBridge c with
      | false => exact absurd hq h
      | true => rfl

/-- FORCED-SHAPE instantiated at the replayed `QbBridge` shape:
the filler hypotheses of `consumed_forced_shape` (cheap violator
`(0,1)`, bounded violators at `N = 10`, breaking witness at
`(3,6)`) are all discharged here for `qBridge`.
CONDITIONAL only in that `qBridge` is the replayed shape of the
sister `QbBridge`, definitionally identical by inspection. -/
theorem qBridge_forced_shape :
    {c : Cost | qBridge c = false}.Finite
    ∧ (∃ (O : Nat → Bool) (p : CircApp.Obj),
        CircApp.costκ CircApp.κcons O p = (3, 6))
    ∧ (∀ p', CircApp.κcons p' = 3 →
        CircApp.costκ CircApp.κcons CircApp.emptyO p' ≠ (3, 6)) := by
  have hbound : ∃ N, ∀ c : Cost, N ≤ bits c + actions c → qBridge c = true := by
    refine ⟨10, fun c hc => ?_⟩
    rw [qBridge_true_iff_not_mem]
    by_cases h1 : c = (0, 1)
    · subst h1; simp [bits, actions] at hc
    · by_cases h3 : c = (3, 6)
      · subst h3; simp [bits, actions] at hc
      · simp [h1, h3]
  have hgap : CircApp.costκ CircApp.κcons (fun _ => true)
      (CircApp.branchCirc, CircApp.falseA) = (3, 6) :=
    Prod.ext CircApp.branchCirc_empty_steps CircApp.branchCirc_oracle_queries
  have hshape := consumed_forced_shape qBridge (0, 1)
    (by simp [qBridge]) (by simp [bits, actions]) hbound
    ⟨fun _ => true, (CircApp.branchCirc, CircApp.falseA), by
      rw [hgap]; simp [qBridge]⟩
  exact ⟨hshape.1, hshape.2.1, hshape.2.2.1⟩

/-! ## Loop_03 update: B0 coding + B1 oracle fragment (BridgeCodingShadow replay)

Verbatim replays from lean/BridgeCodingShadow.lean (read-only sister,
loop_bridgecoding_01), attribution per block. No P=NP/P!=NP claim,
no circuit lower bound. CONDITIONAL labels preserved: the oracle
fragment GAP below is a proved mismatch for the embed coding route,
not an impossibility for all codings.
-/

namespace CodingReplay

/-! ## 5. B1 grounding: embed query count, oracle-free discharge, oracle gap

`embed_snd_eq_zero` is the query-count companion of SlotIIAtom's
`embed_evalnQ_fst_eq_evaln` (same case pattern, attribution): a
query-free embedded code makes 0 oracle queries on success. -/

theorem embed_snd_eq_zero :
    ∀ (k : Nat) (c : Nat.Partrec.Code) (n : Nat) (O : Nat → Bool)
      (y q : Nat),
      OEvalnQ O k (OCode.embed c) n = some (y, q) → q = 0 := by
  intro k
  induction k with
  | zero =>
    intro c n O y q h
    simp [OEvalnQ] at h
  | succ k ihk =>
    intro c
    induction c with
    | zero =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ => simp [OEvalnQ, OCode.embed, hg] at h; omega
    | succ =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ => simp [OEvalnQ, OCode.embed, hg] at h; omega
    | left =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ => simp [OEvalnQ, OCode.embed, hg] at h; omega
    | right =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ => simp [OEvalnQ, OCode.embed, hg] at h; omega
    | pair cf cg ihf ihg =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ =>
        cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) n with
        | none => simp [OEvalnQ, OCode.embed, hg, hcf] at h
        | some p =>
          obtain ⟨x, qx⟩ := p
          cases hcg : OEvalnQ O (k + 1) (OCode.embed cg) n with
          | none => simp [OEvalnQ, OCode.embed, hg, hcf, hcg] at h
          | some p2 =>
            obtain ⟨w, qw⟩ := p2
            have hqx := ihf n O x qx hcf
            have hqw := ihg n O w qw hcg
            simp [OEvalnQ, OCode.embed, hg, hcf, hcg] at h
            omega
    | comp cf cg ihf ihg =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ =>
        cases hcg : OEvalnQ O (k + 1) (OCode.embed cg) n with
        | none => simp [OEvalnQ, OCode.embed, hg, hcg] at h
        | some p =>
          obtain ⟨x, qx⟩ := p
          cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) x with
          | none => simp [OEvalnQ, OCode.embed, hg, hcg, hcf] at h
          | some p2 =>
            obtain ⟨w, qw⟩ := p2
            have hqx := ihg n O x qx hcg
            have hqw := ihf x O w qw hcf
            simp [OEvalnQ, OCode.embed, hg, hcg, hcf] at h
            omega
    | prec cf cg ihf ihg =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.embed, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind] at h
        cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) a with
        | none =>
          cases m with
          | zero => simp [hcf] at h
          | succ y' => simp [hcf] at h
        | some p =>
          obtain ⟨base, qb⟩ := p
          have hqb := ihf a O base qb hcf
          cases m with
          | zero => simp [hcf] at h; omega
          | succ y' =>
            cases hprec : OEvalnQ O k (OCode.embed (.prec cf cg)) (Nat.pair a y') with
            | none =>
              have hprec' : OEvalnQ O k ((OCode.embed cf).prec (OCode.embed cg))
                  (Nat.pair a y') = none := hprec
              simp [hcf, hprec'] at h
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              have hqi := ihk (.prec cf cg) (Nat.pair a y') O i qi hprec
              have hprec' : OEvalnQ O k ((OCode.embed cf).prec (OCode.embed cg))
                  (Nat.pair a y') = some (i, qi) := hprec
              cases hcg : OEvalnQ O (k + 1) (OCode.embed cg)
                  (Nat.pair a (Nat.pair y' i)) with
              | none => simp [hcf, hprec', hcg] at h
              | some p3 =>
                obtain ⟨z, qz⟩ := p3
                have hqz := ihg (Nat.pair a (Nat.pair y' i)) O z qz hcg
                simp [hcf, hprec', hcg] at h
                omega
    | rfind' cf ihf =>
      intro n O y q h
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, hg] at h
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.embed, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind] at h
        cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) (Nat.pair a m) with
        | none => simp [hcf] at h
        | some p =>
          obtain ⟨x, qx⟩ := p
          have hqx := ihf (Nat.pair a m) O x qx hcf
          cases x with
          | zero => simp [hcf] at h; omega
          | succ x' =>
            cases hrec : OEvalnQ O k (OCode.embed (.rfind' cf)) (Nat.pair a (m + 1)) with
            | none =>
              have hrec' : OEvalnQ O k ((OCode.embed cf).rfind')
                  (Nat.pair a (m + 1)) = none := hrec
              simp [hcf, hrec'] at h
            | some p3 =>
              obtain ⟨res, qr⟩ := p3
              have hqr := ihk (.rfind' cf) (Nat.pair a (m + 1)) O res qr hrec
              have hrec' : OEvalnQ O k ((OCode.embed cf).rfind')
                  (Nat.pair a (m + 1)) = some (res, qr) := hrec
              simp [hcf, hrec'] at h
              omega

/-- Query-free embedded codes have `tmCost = (fuel, 0)` at every
fuel, oracle, and input (success: query count 0; failure: `(fuel, 0)`
by definition of `tmCost`). -/
theorem embed_tmCost (code : Nat.Partrec.Code) (F : Nat)
    (O : Nat → Bool) (x : Nat) :
    tmCost O F (OCode.embed code) x = (F, 0) := by
  unfold tmCost
  cases h : OEvalnQ O F (OCode.embed code) x with
  | none => rfl
  | some p =>
    obtain ⟨y, q⟩ := p
    have hq := embed_snd_eq_zero F code x O y q h
    simp [hq]


end CodingReplay

namespace CircApp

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


end CircApp

/-! ## Loop_03 update: B3 identification + transport, B1 oracle fragment

B3 identification status: DEFEQ BY RFL. The Qb definitions in
BridgeInstShadow (`QbBridge` :420), FiniteTableCheckerShadow
(`qBBridgeReplay` :1117), TM2TableShadow (`qBBridgeReplay` :805)
and this file (`qBridge`, loop_02) are textually identical:
`fun c => !(c = (0, 1) || c = (3, 6))`. The sister checker
theorems discharging the named hypotheses below are
`FiniteTableCheckerShadow.tmConstructivePoly_slotBridgeQb`
(:1151, carrier `slotBridgeQb` whose Qb field is
`qBBridgeReplay` by the `falsePairSlot` construction) and
`TM2TableShadow.tm2ConstructivePoly_slotBridgeQb` (:829).
Those files are cited, not imported, so the two instantiated
theorems below are CONDITIONAL on the named sister exhibits
`hSister`/`hSister2`, whose statements are exactly the unfolded
`CheckerOf`/`TM2CheckerOf` shapes for `qBBridgeReplay`. -/

/-- FiniteTableCheckerShadow `qBBridgeReplay`, replayed verbatim. -/
def qBBridgeReplay : Cost → Bool :=
  fun c => !(c = (0, 1) || c = (3, 6))

/-- BridgeInstShadow `QbBridge` form, replayed verbatim. -/
def qBbridgeInstForm : Cost → Bool :=
  fun c => !(c = (0, 1) || c = (3, 6))

/-- Identification lemma: all four spellings are definitionally
equal (identical lambda bodies), so rfl closes it. -/
theorem qBridge_eq_qBBridgeReplay : qBridge = qBBridgeReplay := rfl

/-- Identification lemma, BridgeInst spelling. -/
theorem qBBridgeReplay_eq_qBbridgeInstForm :
    qBBridgeReplay = qBbridgeInstForm := rfl

/-- B3 transport across pointwise Qb equality (OCode grade):
`TMConstructivePoly` unfolds (SlotIIAtom section 25) to the
checker existential over `S.Qb`, so rewriting by the pointwise
equality transports it. -/
theorem tmConstructivePoly_congr_Qb {S T : SlotData}
    (h : ∀ c, S.Qb c = T.Qb c) (hS : TMConstructivePoly S) :
    TMConstructivePoly T := by
  obtain ⟨chk, p, hchk⟩ := hS
  refine ⟨chk, p, fun c => ?_⟩
  obtain ⟨out, q, heval, hiff⟩ := hchk c
  rw [h c] at hiff
  exact ⟨out, q, heval, hiff⟩

/-- TM2 checker shape for an arbitrary `Qb` (unfolded
`TM2ConstructivePoly`, SlotIIAtom section 31). -/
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

/-- B3 transport across pointwise Qb equality (TM2 grade). -/
theorem tm2ConstructivePoly_congr_Qb {S T : SlotData}
    (h : ∀ c, S.Qb c = T.Qb c) (hS : TM2ConstructivePoly S) :
    TM2ConstructivePoly T := by
  obtain ⟨tm, p, enc, z, o, hz, hlen, hex⟩ := hS
  refine ⟨tm, p, enc, z, o, hz, hlen, fun c => ?_⟩
  obtain ⟨cfg, t, ht, hrun, hstk, hhalt⟩ := hex c
  rw [h c] at hstk
  exact ⟨cfg, t, ht, hrun, hstk, hhalt⟩

theorem tm2ConstructivePoly_of_tm2CheckerOf (S : SlotData)
    (h : TM2CheckerOf S.Qb) : TM2ConstructivePoly S := by
  obtain ⟨tm, p, enc, z, o, hz, hlen, hex⟩ := h
  exact ⟨tm, p, enc, z, o, hz, hlen, hex⟩

/-- B3 INSTANTIATED (OCode grade), CONDITIONAL on the named sister
exhibit `hSister` (discharged in tree by
`FiniteTableCheckerShadow.tmConstructivePoly_slotBridgeQb`
modulo the rfl identification above): any carrier slot whose Qb
is pointwise `qBridge` is `TMConstructivePoly`. -/
theorem b3_occode_instantiated (S : SlotData)
    (hS : ∀ c, S.Qb c = qBridge c)
    (hSister : CheckerOf qBBridgeReplay) :
    TMConstructivePoly S :=
  tmConstructivePoly_of_checkerOf S
    (checkerOf_congr (fun c => (hS c).symm) hSister)

/-- B3 INSTANTIATED (TM2 grade), CONDITIONAL on the named sister
exhibit `hSister2` (discharged in tree by
`TM2TableShadow.tm2ConstructivePoly_slotBridgeQb` modulo rfl
identification): any carrier slot whose Qb is pointwise
`qBridge` is `TM2ConstructivePoly`. -/
theorem b3_tm2_instantiated (S : SlotData)
    (hS : ∀ c, S.Qb c = qBridge c)
    (hSister2 : TM2CheckerOf qBBridgeReplay) :
    TM2ConstructivePoly S :=
  tm2ConstructivePoly_of_tm2CheckerOf S
    (by
      obtain ⟨tm, p, enc, z, o, hz, hlen, hex⟩ := hSister2
      refine ⟨tm, p, enc, z, o, hz, hlen, fun c => ?_⟩
      obtain ⟨cfg, t, ht, hrun, hstk, hhalt⟩ := hex c
      have heq : qBBridgeReplay c = S.Qb c := (hS c).symm
      rw [heq] at hstk
      exact ⟨cfg, t, ht, hrun, hstk, hhalt⟩)

/-- B1 oracle-fragment GAP, exact BridgeCodingShadow statement
(`b1_oracle_fragment_gap` :995) in CircApp replay form: at
`branchCirc` the always-true oracle cost is `(3, 6)`, while every
query-free embedded code has tmCost `(3, 0)` at fuel 3 (via
`CodingReplay.embed_tmCost`). This is a proved mismatch for the
embed coding route, NOT an impossibility for all codings.
Named here as `GAP_ORACLE_FRAGMENT`; proved below, not assumed. -/
def GAP_ORACLE_FRAGMENT : Prop :=
  ∀ (code : Nat.Partrec.Code) (O' : Nat → Bool) (x : Nat),
    tmCost O' (CircApp.κcons (CircApp.branchCirc, CircApp.falseA))
        (OCode.embed code) x
      ≠ CircApp.costκ CircApp.κcons (fun _ => true)
          (CircApp.branchCirc, CircApp.falseA)

theorem gap_oracle_fragment_proved : GAP_ORACLE_FRAGMENT := by
  intro code O' x h
  rw [CodingReplay.embed_tmCost] at h
  have hcost : CircApp.costκ CircApp.κcons (fun _ => true)
      (CircApp.branchCirc, CircApp.falseA) = (3, 6) :=
    Prod.ext CircApp.branchCirc_empty_steps CircApp.branchCirc_oracle_queries
  rw [hcost] at h
  have hsnd := congrArg Prod.snd h
  simp at hsnd

/-- B1 tmCost form DISCHARGED for the oracle-free fragment
(BridgeCodingShadow `b1_oracleFree_discharged` :977, replay form):
for oracle-free `c`, the consumed frozen cost equals a tmCost at
the frozen beta via an embedded code. (Any embedded code works,
since `embed_tmCost` gives `(beta, 0)` for every embed code; the
sister proof takes its code from `exists_evalCode`.) CONDITIONAL
boundary: this covers only the oracle-free fragment; the oracle
fragment is `GAP_ORACLE_FRAGMENT` above. -/
theorem b1_oracleFree_discharged_circApp {c : CircApp.Circ}
    (hc : CircApp.oracleFree c = true) (a : Nat → Bool) :
    ∃ code : Nat.Partrec.Code, ∀ (O O' : Nat → Bool) (x : Nat),
      CircApp.costκ CircApp.κcons O (c, a)
        = tmCost O' (CircApp.κcons (c, a)) (OCode.embed code) x := by
  refine ⟨.zero, fun O O' x => ?_⟩
  show (CircApp.κcons (c, a), (CircApp.evalC O a c).2.1) = _
  rw [CircApp.queries_eq_zero_of_oracleFree c hc O a,
    CodingReplay.embed_tmCost]

/-- B0 route-a retraction restated (BridgeCodingShadow
`decode_encode`, replayed in CircApp): `decode ∘ encode = id` on
Circ. The reverse direction (`BridgeData.encode_decode`,
surjectivity onto all of `OCode × Nat`) is NOT discharged by this
coding and remains OPEN; see loop_bridgetransfer_03. -/
theorem b0_decode_encode_circApp (c : CircApp.Circ) :
    CircApp.decode (CircApp.encode c) = c :=
  CircApp.decode_encode c

/-! ## Axiom audit -/

#print axioms no_barrier_of_richPad
#print axioms not_attainableBreakingClock_codeonly
#print axioms finite_false_of_bounded
#print axioms break_cost_lt_of_bounded
#print axioms gap_concrete
#print axioms separated_shape
#print axioms checker_transfer
#print axioms checker_transfer_of_tm2
#print axioms CircApp.size_attainableBreaking
#print axioms CircApp.size_not_richPadC
#print axioms CircApp.consumed_separated
#print axioms CircApp.consumed_not_richPadC
#print axioms b1_steps_not_frozen
#print axioms size_no_barrier
#print axioms steps_no_barrier
#print axioms consumed_forced_shape
#print axioms tmConstructivePoly_of_checkerOf
#print axioms qBridge_false_iff
#print axioms qBridge_forced_shape
#print axioms qBridge_eq_qBBridgeReplay
#print axioms tmConstructivePoly_congr_Qb
#print axioms tm2ConstructivePoly_congr_Qb
#print axioms b3_occode_instantiated
#print axioms b3_tm2_instantiated
#print axioms CodingReplay.embed_tmCost
#print axioms CircApp.decode_encode
#print axioms CircApp.queries_eq_zero_of_oracleFree
#print axioms gap_oracle_fragment_proved
#print axioms b1_oracleFree_discharged_circApp
#print axioms b0_decode_encode_circApp

end BridgeTransferShadow
