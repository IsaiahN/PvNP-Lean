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

/-! ## Loop_04 update: B1 trichotomy machinery (BridgeCodingShadow loop_02 replay)

Verbatim replays from lean/BridgeCodingShadow.lean sections 3, 7, 8
(read-only sister, loop_bridgecoding_02), inside CircApp so Circ/evalC
resolve to the loop_02 replay. assign/AlgC/bridgeBetaC are the
BridgeInst Alg-grade forms (assignment Nat code by testBit).
No P=NP/P!=NP claim, no circuit lower bound.
-/

namespace CircApp

/-- Assignment from a Nat code (BridgeInst/BridgeCoding form). -/
def assign (code : Nat) (i : Nat) : Bool := Nat.testBit code i

/-- Alg-grade circuit points (BridgeInst form). -/
abbrev AlgC := Circ × Nat

/-- Frozen consumed beta at Alg grade: empty-oracle steps. -/
def bridgeBetaC (p : AlgC) : Nat := stepsOf emptyO (assign p.2) p.1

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

/-- Ite-free fragment predicate (no `iteC` node). -/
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

theorem fuel1_eval : ∀ (code : OCode) (x : Nat) (O : Nat → Bool)
    (y q : Nat), OEvalnQ O 1 code x = some (y, q) →
      x = 0 ∧ ∀ O' : Nat → Bool, O' 0 = O 0 →
        OEvalnQ O' 1 code x = some (y, q) := by
  intro code
  induction code with
  | zero =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = (0, 0) := by
        have hh : OEvalnQ O 1 (.zero : OCode) 0 = some (0, 0) := by simp [OEvalnQ]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' _ => by simp [OEvalnQ]⟩
    | succ x' => simp [OEvalnQ] at h
  | succ =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = (1, 0) := by
        have hh : OEvalnQ O 1 (.succ : OCode) 0 = some (1, 0) := by simp [OEvalnQ]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' _ => by simp [OEvalnQ]⟩
    | succ x' => simp [OEvalnQ] at h
  | left =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = (0, 0) := by
        have hh : OEvalnQ O 1 (.left : OCode) 0 = some (0, 0) := by
          simp [OEvalnQ, show Nat.unpair 0 = (0, 0) from rfl]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' _ => by simp [OEvalnQ]⟩
    | succ x' => simp [OEvalnQ] at h
  | right =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = (0, 0) := by
        have hh : OEvalnQ O 1 (.right : OCode) 0 = some (0, 0) := by
          simp [OEvalnQ, show Nat.unpair 0 = (0, 0) from rfl]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' _ => by simp [OEvalnQ]⟩
    | succ x' => simp [OEvalnQ] at h
  | query =>
    intro x O y q h
    cases x with
    | zero =>
      have h' : (y, q) = ((if O 0 then 1 else 0), 1) := by
        have hh : OEvalnQ O 1 (.query : OCode) 0
            = some ((if O 0 then 1 else 0), 1) := by
          simp [OEvalnQ]
        rw [hh] at h
        exact (Option.some.inj h).symm
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨rfl, fun O' hO' => by simp [OEvalnQ, hO']⟩
    | succ x' => simp [OEvalnQ] at h
  | pair cf cg ihf ihg =>
    intro x O y q h
    cases x with
    | zero =>
      cases hcf : OEvalnQ O 1 cf 0 with
      | none => simp [OEvalnQ, hcf] at h
      | some p =>
        obtain ⟨u, qu⟩ := p
        cases hcg : OEvalnQ O 1 cg 0 with
        | none => simp [OEvalnQ, hcf, hcg] at h
        | some p2 =>
          obtain ⟨v, qv⟩ := p2
          obtain ⟨-, tf⟩ := ihf 0 O u qu hcf
          obtain ⟨-, tg⟩ := ihg 0 O v qv hcg
          have h' : (y, q) = (Nat.pair u v, qu + qv) := by
            have hh : OEvalnQ O 1 (.pair cf cg) 0
                = some (Nat.pair u v, qu + qv) := by
              simp [OEvalnQ, hcf, hcg]
            rw [hh] at h
            exact (Option.some.inj h).symm
          simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact ⟨rfl, fun O' hO' => by
            simp [OEvalnQ, tf O' hO', tg O' hO']⟩
    | succ x' => simp [OEvalnQ] at h
  | comp cf cg ihf ihg =>
    intro x O y q h
    cases x with
    | zero =>
      cases hcg : OEvalnQ O 1 cg 0 with
      | none => simp [OEvalnQ, hcg] at h
      | some p =>
        obtain ⟨u, qu⟩ := p
        obtain ⟨-, tg⟩ := ihg 0 O u qu hcg
        cases hcf : OEvalnQ O 1 cf u with
        | none => simp [OEvalnQ, hcg, hcf] at h
        | some p2 =>
          obtain ⟨v, qv⟩ := p2
          obtain ⟨hu, tf⟩ := ihf u O v qv hcf
          have h' : (y, q) = (v, qu + qv) := by
            have hh : OEvalnQ O 1 (.comp cf cg) 0
                = some (v, qu + qv) := by
              simp [OEvalnQ, hcg, hcf]
            rw [hh] at h
            exact (Option.some.inj h).symm
          simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          subst hu
          exact ⟨rfl, fun O' hO' => by
            simp [OEvalnQ, tg O' hO', tf O' hO']⟩
    | succ x' => simp [OEvalnQ] at h
  | prec cf cg ihf ihg =>
    intro x O y q h
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    cases hpm : Nat.pair a m with
    | succ n => simp [OEvalnQ, hpm] at h
    | zero =>
      have ham : a = 0 ∧ m = 0 := by
        have h2 := Nat.add_le_pair a m
        omega
      obtain ⟨rfl, rfl⟩ := ham
      cases hcf : OEvalnQ O 1 cf 0 with
      | none => simp [OEvalnQ, hpm, hcf] at h
      | some p =>
        obtain ⟨base, qb⟩ := p
        obtain ⟨-, tf⟩ := ihf 0 O base qb hcf
        have h' : (y, q) = (base, qb) := by
          have hh : OEvalnQ O 1 (.prec cf cg) (Nat.pair 0 0)
              = some (base, qb) := by
            simp [OEvalnQ, hpm, hcf, Nat.unpaired,
              show Nat.unpair 0 = (0, 0) from rfl]
          rw [hh] at h
          exact (Option.some.inj h).symm
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨hpm, fun O' hO' => by
          simp [OEvalnQ, hpm, tf O' hO', Nat.unpaired,
            show Nat.unpair 0 = (0, 0) from rfl]⟩
  | rfind' cf ihf =>
    intro x O y q h
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    cases hpm : Nat.pair a m with
    | succ n => simp [OEvalnQ, hpm] at h
    | zero =>
      have ham : a = 0 ∧ m = 0 := by
        have h2 := Nat.add_le_pair a m
        omega
      obtain ⟨rfl, rfl⟩ := ham
      cases hcf : OEvalnQ O 1 cf (Nat.pair 0 0) with
      | none =>
        simp only [hpm] at hcf
        simp [OEvalnQ, hpm, hcf] at h
      | some p =>
        obtain ⟨u, qu⟩ := p
        obtain ⟨hp0, tf⟩ := ihf (Nat.pair 0 0) O u qu hcf
        simp only [hpm] at hcf tf
        cases u with
        | zero =>
          have hh : OEvalnQ O 1 (.rfind' cf) (Nat.pair 0 0)
              = some (0, qu) := by
            simp [OEvalnQ, hpm, hcf, Nat.unpaired,
              show Nat.unpair 0 = (0, 0) from rfl]
          rw [hh] at h
          have h' : (y, q) = (0, qu) := (Option.some.inj h).symm
          simp only [Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact ⟨hp0, fun O' hO' => by
            simp [OEvalnQ, hpm, hcf, tf O' hO', Nat.unpaired,
              show Nat.unpair 0 = (0, 0) from rfl]⟩
        | succ u' =>
          simp [OEvalnQ, hpm, hcf, Nat.unpaired,
            show Nat.unpair 0 = (0, 0) from rfl] at h

/-- OBSTRUCTION (route (b)): no coding `encode`/`decode` (no
retraction hypothesis needed) preserves `evalC` value and queries
as an `OEvalnQ` evaluation at the frozen consumed fuel
`bridgeBetaC`, on the oracle fragment. Witness shape:
`oracleLeaf k` at beta 1, where fuel-1 evaluations depend only on
the transported oracle's bit at index 0, while the leaf's value is
the transported oracle at the leaf target point of `AlgC`. Hence
no BridgeData-style `tmCost`-at-beta grounding with eval
preservation exists for circuits containing `oracleLeaf` gates.
(Section 7 grounds the ite-free oracle fragment at sufficient
fuel instead.) -/
theorem no_evalPreserving_at_betaCons :
    ¬ ∃ (encode : AlgC → OCode × Nat) (decode : OCode × Nat → AlgC),
      ∀ (O : AlgC → Bool) (p : AlgC), ∃ y q,
        OEvalnQ (fun n => O (decode (OCode.query, n))) (bridgeBetaC p)
            (encode p).1 (encode p).2 = some (y, q)
          ∧ q = (evalC (fun n => O (p.1, Nat.pair p.2 n))
              (assign p.2) p.1).2.1
          ∧ y = (if (evalC (fun n => O (p.1, Nat.pair p.2 n))
              (assign p.2) p.1).1 then 1 else 0) := by
  rintro ⟨encode, decode, H⟩
  have key : ∀ k : Nat,
      (Circ.oracleLeaf k, Nat.pair 0 k) ≠ decode (OCode.query, 0) → False := by
    intro k hk
    set target : AlgC := (Circ.oracleLeaf k, Nat.pair 0 k) with htarget
    set Oa : AlgC → Bool := fun A => if A = target then true else false with hOa
    obtain ⟨ya, qa, ha, -, hya⟩ := H Oa (Circ.oracleLeaf k, 0)
    obtain ⟨yb, qb, hb, -, hyb⟩ := H (fun _ => false) (Circ.oracleLeaf k, 0)
    have hbeta : bridgeBetaC (Circ.oracleLeaf k, 0) = 1 := rfl
    rw [hbeta] at ha hb
    obtain ⟨hx0, htransfer⟩ := fuel1_eval (encode (Circ.oracleLeaf k, 0)).1
      (encode (Circ.oracleLeaf k, 0)).2
      (fun n => Oa (decode (OCode.query, n))) ya qa ha
    have hagree : (fun n => (fun _ => false) (decode (OCode.query, n))) 0
        = (fun n => Oa (decode (OCode.query, n))) 0 := by
      show (false : Bool) = Oa (decode (OCode.query, 0))
      rw [hOa]
      simp [show decode (OCode.query, 0) ≠ target from fun h => hk h.symm]
    have hb' := htransfer (fun n => (fun _ => false) (decode (OCode.query, n)))
      hagree
    have hyy : ya = yb := by
      have h := Option.some.inj (hb'.symm.trans hb)
      exact congrArg Prod.fst h
    have hya1 : ya = 1 := by
      rw [hya]
      simp [evalC, hOa, htarget]
    have hyb0 : yb = 0 := by
      rw [hyb]
      simp [evalC]
    omega
  by_cases hd : decode (OCode.query, 0)
      = (Circ.oracleLeaf 1, Nat.pair 0 1)
  · exact key 2 (by
      intro hcon
      rw [hd] at hcon
      simp at hcon)
  · exact key 1 (fun h => hd h.symm)

end CircApp

/-! ## Loop_04 update: B1 trichotomy (bridgecoding_02)

Status of BridgeData B1 after loop_bridgecoding_02 (f68967f5),
replacing the loop_03 GAP_ORACLE_FRAGMENT status for the oracle
fragment:

- B1-itefree-grounded: DISCHARGED at sufficient fuel on the
  ite-free oracle fragment. Exact sister form
  (`BridgeCodingShadow.prog_tmCost_iteFree` :1717, replayed in
  CircApp above): for ite-free c, some fuel F gives
  tmCost O F (prog acode c) 0 = (F, evalC queries). The fuel F is
  existential (sufficient fuel), NOT the frozen beta.
- B1-frozen-impossible: PROVED obstruction at frozen beta for
  any coding with eval preservation
  (`BridgeCodingShadow.no_evalPreserving_at_betaCons` :1958,
  replayed in CircApp as no_evalPreserving_at_betaCons): no
  encode/decode preserves evalC value+queries as an OEvalnQ
  evaluation at fuel bridgeBetaC on oracleLeaf gates. Hence the
  frozen tmCost-at-beta B1 form (BridgeData.tm_grounded with
  beta = bridgeBeta) is FALSE for the oracle fragment, with the
  eval-preservation qualifier exactly as stated there.
- B1-lazy-iteC: OPEN, named hypothesis GAP_LAZY_ITEC below. The
  prog iteC arm is eager; lazy exactness (only the taken branch
  queried/counted) is not discharged by prog_correct_iteFree,
  which covers only the ite-free fragment. -/

/-- B1-variant (sufficient fuel): abstract bridge data whose
grounding field is the existential-fuel form: for every oracle
and algorithm there are a code and a fuel F with costO equal to
the tmCost of that code at F (oracle transported along decode,
input component from encode). Beside the frozen tmCost variant
(`BridgeData.tm_grounded`) and the consumed costFun variant
(`BridgeData.TMGroundedConsumed`). Other BridgeData fields
(coding retraction, B2, universal, checker, status) carry over
unchanged and are not repeated here. -/
structure SufficientFuelBridgeData where
  Alg : Type
  encode : Alg → OCode × Nat
  decode : OCode × Nat → Alg
  encode_decode : ∀ p, encode (decode p) = p
  costO : (Alg → Bool) → Alg → Cost
  grounded_sufficientFuel : ∀ (O : Alg → Bool) (A : Alg),
    ∃ (F : Nat) (code : OCode),
      costO O A = tmCost (fun n => O (decode (OCode.query, n)))
        F code (encode A).2

/-- Sufficient-fuel grounded predicate for a Circ prog family at
index-oracle grade (the exact prog_tmCost_iteFree shape). -/
def SufficientFuelGrounded (progOf : Nat → CircApp.Circ → OCode) : Prop :=
  ∀ (c : CircApp.Circ), CircApp.iteFree c = true →
    ∀ (O : Nat → Bool) (acode : Nat), ∃ F : Nat,
      tmCost O F (progOf acode c) 0
        = (F, CircApp.queriesOf O (CircApp.assign acode) c)

/-- B1-itefree-grounded DISCHARGED for prog (replayed
prog_tmCost_iteFree): the sufficient-fuel predicate holds.
This is the ite-free fragment only; see GAP_LAZY_ITEC. -/
theorem sufficientFuel_prog : SufficientFuelGrounded CircApp.prog := by
  intro c hc O acode
  obtain ⟨F, hF⟩ := CircApp.prog_tmCost_iteFree hc O acode
  exact ⟨F, hF⟩

/-- B1-lazy-iteC OPEN named hypothesis: a prog family preserving
evalC value+queries at some fuel for ALL circuits, including
lazy iteC (exact lazy counts). Not proved here; the eager prog
arm does not discharge it. CONDITIONAL label wherever used. -/
def GAP_LAZY_ITEC : Prop :=
  ∃ progL : Nat → CircApp.Circ → OCode,
    ∀ (c : CircApp.Circ) (O : Nat → Bool) (acode : Nat), ∃ F : Nat,
      OEvalnQ O F (progL acode c) 0
        = some ((if (CircApp.evalC O (CircApp.assign acode) c).1 then 1 else 0),
          (CircApp.evalC O (CircApp.assign acode) c).2.1)

/-- B1-frozen-impossible restated at transfer grade (replayed
BridgeCodingShadow.no_evalPreserving_at_betaCons, CircApp form):
no coding preserves evaluation at frozen bridgeBetaC on the
oracle fragment. Consequently BridgeData.tm_grounded with
beta = frozen bridgeBeta and eval preservation is FALSE there;
this does not touch the sufficient-fuel form above or the
oracle-free fragment discharge (loop_03). -/
theorem b1_frozen_impossible :
    ¬ ∃ (encode : CircApp.AlgC → OCode × Nat)
        (decode : OCode × Nat → CircApp.AlgC),
      ∀ (O : CircApp.AlgC → Bool) (p : CircApp.AlgC), ∃ y q,
        OEvalnQ (fun n => O (decode (OCode.query, n))) (CircApp.bridgeBetaC p)
            (encode p).1 (encode p).2 = some (y, q)
          ∧ q = (CircApp.evalC (fun n => O (p.1, Nat.pair p.2 n))
              (CircApp.assign p.2) p.1).2.1
          ∧ y = (if (CircApp.evalC (fun n => O (p.1, Nat.pair p.2 n))
              (CircApp.assign p.2) p.1).1 then 1 else 0) :=
  CircApp.no_evalPreserving_at_betaCons

/-! ## Loop_05 update: progL lazy coding + leak characterization (BridgeCodingShadow loop_03/04 replay)

Verbatim replays from lean/BridgeCodingShadow.lean sections 9-12
(read-only sister, loop_bridgecoding_03/04) inside CircApp:
progL/lazyQ/progL_correct, iteElseFree fragment, leakCirc witness,
B0 prog-image section (Alg replaced by AlgC), leakQ/leakZeroAt
characterization, prog head image + on-image decode.
No P=NP/P!=NP claim, no circuit lower bound.
-/

namespace CircApp

/-- Pair bound used for guard estimates: `a, b ≤ 1 → pair a b ≤ 3`. -/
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

/-- `constNat` head constructors are only `.zero`/`.comp`. -/
theorem constNat_ne_rfind : ∀ (k : Nat) (cf : OCode),
    constNat k ≠ .rfind' cf := by
  intro k cf h
  cases k with
  | zero => simp [constNat] at h
  | succ k => simp [constNat] at h

/-- Image characterization (head form): `prog` never produces a
`.rfind'` head code. -/
theorem prog_ne_rfind : ∀ (acode : Nat) (c : Circ) (cf : OCode),
    prog acode c ≠ .rfind' cf := by
  intro acode c cf h
  cases c with
  | constF => simp [prog] at h
  | constT => exact constNat_ne_rfind 1 cf h
  | input i => exact constNat_ne_rfind _ cf h
  | oracleLeaf k => simp [prog] at h
  | notC c => simp [prog] at h
  | andC x y => simp [prog] at h
  | orC x y => simp [prog] at h
  | oracleOf c => simp [prog] at h
  | iteC cond x y => simp [prog] at h

/-- BridgeData-shaped encoding from the section 7 programs. -/
def encodeProg (p : AlgC) : OCode × Nat := (prog p.2 p.1, 0)

/-- REFUTED (Task 2): no decode makes `encodeProg` surjective onto
`OCode × Nat`; in particular BridgeData `encode_decode` fails for
this coding with every decode. -/
theorem encodeProg_not_surjective :
    ¬ ∀ decode : OCode × Nat → AlgC, ∀ q, encodeProg (decode q) = q := by
  intro h
  have hh := h (fun _ => (.constF, 0)) (.rfind' .zero, 0)
  exact prog_ne_rfind 0 .constF .zero (congrArg Prod.fst hh)

/-- `prog` collides on assignment bits (`input 0` vs `input 1` at
code 0), so no decode gives `decode o encodeProg = id` either. -/
theorem encodeProg_no_retraction :
    ¬ ∃ decode : OCode × Nat → AlgC, ∀ p, decode (encodeProg p) = p := by
  rintro ⟨decode, hdec⟩
  have hcode : encodeProg (.input 0, 0) = encodeProg (.input 1, 0) := rfl
  have h1 := hdec (.input 0, 0)
  have h2 := hdec (.input 1, 0)
  rw [hcode] at h1
  have heq : (Circ.input 0, 0) = (Circ.input 1, 0) := h1.symm.trans h2
  exact absurd heq (by decide)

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

/-- On-image reverse equation for `encodeProg` (choice section;
no computability claimed). -/
theorem encodeProg_decode_on_image :
    ∃ decode : OCode × Nat → AlgC,
      ∀ q, (∃ p, encodeProg p = q) → encodeProg (decode q) = q := by
  classical
  refine ⟨fun q => if h : ∃ p, encodeProg p = q
    then Classical.choose h else (.constF, 0), fun q hq => ?_⟩
  simp only [dif_pos hq]
  exact Classical.choose_spec hq

end CircApp

/-! ## Loop_05 update: refined B1 (leak characterization), B0 status

Refinements over loop_04 (bridgecoding_04 landed):
- GAP_LAZY_ITEC (loop_04) is superseded for the progL route by
  the leak characterization: progL query count is exactly
  lazyQ = evalC queries + leakQ pointwise, and progL is
  lazy-exact at (O, acode) iff leakZeroAt holds pointwise.
  GAP_LAZY_ITEC as stated there (some prog family exact on ALL
  circuits) remains OPEN in general: progL fails it at leakCirc,
  and no general-coding impossibility is claimed (sister header).
- B1-lazy field (precise): for progL, tmCost grounding at
  sufficient fuel holds exactly on leakZeroAt points (theorem
  b1_lazy_tmCost_at_leakZeroAt below); structurally,
  iteElseFree is sufficient (progL_tmCost_exact in CircApp) but
  not necessary pointwise (leakQ_zero_not_imp_iteElseFree).
- Frozen-beta obstruction unchanged: b1_frozen_impossible
  (loop_04) still refutes frozen tmCost-at-bridgeBeta grounding
  with eval preservation on the oracle fragment, any coding.
- B0 status table: Nat coding decode_encode proved (loop_03);
  Nat coding on-image reverse proved
  (b0_nat_encode_decode_on_image); prog coding global
  surjectivity and retraction both REFUTED
  (b0_encodeProg_not_surjective, b0_encodeProg_no_retraction);
  prog on-image reverse by choice proved
  (b0_encodeProg_decode_on_image); prog heads in {.zero,.comp}
  (b0_prog_head). Global BridgeData.encode_decode remains OPEN. -/

/-- Lazy characterization at BridgeData grade: progL query count
is evalC queries plus the explicit leak term, pointwise. -/
theorem b1_lazy_characterization (c : CircApp.Circ) (O a : Nat → Bool) :
    CircApp.lazyQ O a c
      = CircApp.queriesOf O a c + CircApp.leakQ O a c :=
  CircApp.lazyQ_eq_evalC_add_leak c O a

/-- B1-lazy tmCost grounding on leakZeroAt points: sufficient
fuel exists with tmCost second coordinate the true lazy query
count. This is the refined B1-lazy field for progL. -/
theorem b1_lazy_tmCost_at_leakZeroAt (c : CircApp.Circ)
    (O : Nat → Bool) (acode : Nat)
    (hz : CircApp.leakZeroAt O (CircApp.assign acode) c) :
    ∃ F : Nat, tmCost O F (CircApp.progL acode c) 0
      = (F, CircApp.queriesOf O (CircApp.assign acode) c) := by
  obtain ⟨F, hF⟩ :=
    (CircApp.progL_exact_iff_leakZeroAt c O acode).mpr hz
  exact ⟨F, by rw [tmCost, hF]; rfl⟩

/-- Lazy fragment FORCED-SHAPE-EXACTNESS: progL lazy exactness at
a point is equivalent to leakZeroAt there (no unconditional
exactness claimed; leakCirc below is the forced non-exact case). -/
theorem lazy_forced_shape_exact_iff (c : CircApp.Circ)
    (O : Nat → Bool) (acode : Nat) :
    (∃ F : Nat, OEvalnQ O F (CircApp.progL acode c) 0
        = some ((if (CircApp.evalC O (CircApp.assign acode) c).1
            then 1 else 0),
          CircApp.queriesOf O (CircApp.assign acode) c))
      ↔ CircApp.leakZeroAt O (CircApp.assign acode) c :=
  CircApp.progL_exact_iff_leakZeroAt c O acode

/-- Leak witness values: leakQ at leakCirc under the true oracle
is exactly 2 (lazyQ 4 = evalC queries 2 + leak 2). -/
theorem leakQ_at_leakCirc :
    CircApp.leakQ (fun _ => true) (CircApp.assign 0) CircApp.leakCirc = 2 := by
  have hsum := CircApp.lazyQ_eq_evalC_add_leak CircApp.leakCirc
    (fun _ => true) (CircApp.assign 0)
  rw [CircApp.leakCirc_lazyQ, CircApp.leakCirc_evalC_queries] at hsum
  omega

/-- progL is not lazy-exact at leakCirc (the progL route does not
discharge GAP_LAZY_ITEC as stated in loop_04; a general
impossibility for arbitrary codings is NOT claimed). -/
theorem progL_not_exact_at_leakCirc :
    ¬ ∃ F : Nat, OEvalnQ (fun _ => true) F
        (CircApp.progL 0 CircApp.leakCirc) 0
      = some ((if (CircApp.evalC (fun _ => true) (CircApp.assign 0)
            CircApp.leakCirc).1 then 1 else 0),
          CircApp.queriesOf (fun _ => true) (CircApp.assign 0)
            CircApp.leakCirc) := by
  rw [lazy_forced_shape_exact_iff]
  intro hz
  have h0 := (CircApp.leakQ_eq_zero_iff CircApp.leakCirc
    (fun _ => true) (CircApp.assign 0)).mpr hz
  rw [leakQ_at_leakCirc] at h0
  exact absurd h0 (by decide)

/-- B0: prog coding heads are only .zero/.comp (image
characterization, replayed prog_head). -/
theorem b0_prog_head (acode : Nat) (c : CircApp.Circ) :
    CircApp.prog acode c = .zero
      ∨ ∃ cf cg : OCode, CircApp.prog acode c = .comp cf cg :=
  CircApp.prog_head acode c

/-- B0: prog coding global surjectivity REFUTED (replayed
encodeProg_not_surjective): no decode gives
encodeProg (decode q) = q for all q. -/
theorem b0_encodeProg_not_surjective :
    ¬ ∀ decode : OCode × Nat → CircApp.AlgC, ∀ q,
      CircApp.encodeProg (decode q) = q :=
  CircApp.encodeProg_not_surjective

/-- B0: prog coding retraction REFUTED (replayed
encodeProg_no_retraction): assignment-bit collisions, no decode
gives decode o encodeProg = id. -/
theorem b0_encodeProg_no_retraction :
    ¬ ∃ decode : OCode × Nat → CircApp.AlgC, ∀ p,
      decode (CircApp.encodeProg p) = p :=
  CircApp.encodeProg_no_retraction

/-- B0: prog coding on-image reverse by choice (replayed
encodeProg_decode_on_image): some decode satisfies the reverse
equation on the range of encodeProg only. -/
theorem b0_encodeProg_decode_on_image :
    ∃ decode : OCode × Nat → CircApp.AlgC,
      ∀ q, (∃ p, CircApp.encodeProg p = q)
        → CircApp.encodeProg (decode q) = q :=
  CircApp.encodeProg_decode_on_image

/-- B0: Nat coding on-image reverse (replayed
encode_decode_on_image): encode (decode n) = n on the range of
the Nat encode. Global surjectivity onto OCode x Nat for a
BridgeData coding remains OPEN. -/
theorem b0_nat_encode_decode_on_image : ∀ n : Nat,
    (∃ c : CircApp.Circ, CircApp.encode c = n)
      → CircApp.encode (CircApp.decode n) = n :=
  CircApp.encode_decode_on_image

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
#print axioms CircApp.prog_tmCost_iteFree
#print axioms CircApp.prog_correct_iteFree
#print axioms CircApp.fuel1_eval
#print axioms CircApp.no_evalPreserving_at_betaCons
#print axioms sufficientFuel_prog
#print axioms b1_frozen_impossible
#print axioms CircApp.progL_correct
#print axioms CircApp.lazyQ_eq_evalC_add_leak
#print axioms CircApp.leakQ_eq_zero_iff
#print axioms CircApp.progL_exact_iff_leakZeroAt
#print axioms b1_lazy_tmCost_at_leakZeroAt
#print axioms lazy_forced_shape_exact_iff
#print axioms progL_not_exact_at_leakCirc
#print axioms b0_prog_head
#print axioms b0_encodeProg_not_surjective
#print axioms b0_encodeProg_decode_on_image
#print axioms b0_nat_encode_decode_on_image

end BridgeTransferShadow
