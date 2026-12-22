import SlotIIAtom

/-!
# Frontier tier port shadow (B3a): ACC0-THR replay skeleton

CONDITIONAL mathematics only. No P=NP claim, no P!=NP claim, no
circuit lower bound claim of our own. Every external statement
below is a named hypothesis shape (`AccThrDeciderHyp`,
`NQuasiPSeparationHyp`, `AccThrDeciderToCheckerCoding`) whose
provenance is the read-only clone
`C:\Users\Admin\Desktop\decode\cslib-frontier-latest` at commit
`4e3058677529fddd9cbef66184387b976c00e4b0` (PR endpoints verified
in `frontiertier_01`, re-opened in this room). Nothing here
asserts that any hypothesis below is inhabited in our model, and
nothing here imports the clone (see the dependency assessment in
`papers/loop_frontierport_01.md`: toolchain v4.37.0 upstream
against v4.36.0 here, so a direct path dependency is infeasible
without a whole-repo pin bump; this file is the replay skeleton
that stands regardless of that verdict).

## Clone signatures, quoted (opened in-room)

`CslibFrontier/Computability/Circuit/Boolean/SymAnd/ACC0/ThrSAT.lean`
lines 761-771 (`exists_accThrSAT_decider`, decision-only; the
counting #SAT form of [Williams2014Thr] Theorem 1.2 "remains
open" per the clone's own scope note at lines 26-36):

  theorem exists_accThrSAT_decider (m d : Nat) :
      Exists (eps delta c0 : Real), 0 < eps /\ eps < delta /\
        delta < 1 /\ 0 < c0 /\
        Exists (decideSAT : (Sigma n, AccThrCircuit n 1) -> Bool)
          (T S : (Sigma n, AccThrCircuit n 1) -> Nat),
          ComputableInOWithOutput decideSAT (encAccThrCircuit 1)
            encBool T S /\
          (forall c, c.2.topDepth <= d ->
            ((encAccThrCircuit 1 c).length : Real)
              <= (2 : Real) ^ ((c.1 : Real) ^ eps) ->
            (decideSAT c = true <->
              Exists x : BitString c.1, c.2.eval m x 0 = true)) /\
          Exists M : Nat, forall c, c.2.topDepth <= d ->
            ((encAccThrCircuit 1 c).length : Real)
              <= (2 : Real) ^ ((c.1 : Real) ^ eps) ->
            (T c : Real) <= M * (2 : Real)
              ^ ((c.1 : Real) - c0 * (c.1 : Real) ^ delta) + M

`.../SymAnd/ACC0/NQuasiPNotACC0Thr.lean` lines 203-204
(`not_forall_NQuasiP_mem_ACC0Thr`, the `kappa = 1` case at line
177), against `ACC0Thr` defined at
`.../ACC0/ThresholdClass.lean:190` as
`ACC0Thr := union over m <= 2 of AC0ModThr m` (Set (Language
Bool), `RealAccThrCircuit` circuits of constant top depth and
polynomial size):

  theorem not_forall_NQuasiP_mem_ACC0Thr :
      Not (forall L : Language Bool,
        (L : Set (List Bool)) in NQuasiP encBits -> L in ACC0Thr)

The `ThrEval` barrel (`SymAnd/ACC0/ThrEval.lean`) sits under
`ThrSAT` in the clone; no endpoint used here is stated through
it directly.

## Bridge mapping (precise; see `accThrDischarge` below)

Fields are those of `BridgeData` in `lean/BridgeTransferShadow.lean`
(read-only sister; replayed here only in the shapes named):

- B0 coding (`encode`/`decode`/`encode_decode` retraction):
  PARTIAL only. The clone has an encoding `encAccThrCircuit 1`
  with a length function, but neither endpoint above states a
  decode retraction `encode (decode p) = p` in our `OCode x Nat`
  coding. Not discharged.
- B1 grounding (`tm_grounded`: `costO O A = tmCost` of the
  transported oracle at `beta (encode A)`): PARTIAL only. The
  clone supplies the semantic side a grounding proof must match
  (`C.eval m x 0`, `topDepth`, `size`, encoding length), but no
  endpoint states any equality with our `tmCost`/`costFun`
  dynamics. The exact remaining lemma is the `tmCost` equality
  itself, not an eval agreement. Not discharged.
- B2 (`costA_bool`, algebraic evaluator agrees with boolean
  cost): NOT discharged. Neither endpoint mentions an
  integer/algebraic evaluator.
- B3 checker (`BridgeData.checker`, replayed as `CheckerOf`
  below: an `OCode` checker, polynomial fuel in `c.1 + c.2`,
  empty oracle, `out = 0` iff `Qb c`): discharged ONLY modulo
  the named coding lemma `AccThrDeciderToCheckerCoding`. The
  clone decider runs on native multi-tape Turing machines
  (`ComputableInOWithOutput`) deciding satisfiability of a
  circuit input, with runtime bound in the input length `n`
  (`M * 2^(n - c0 * n^delta) + M`). Our checker shape differs in
  three named ways, all packed into that lemma: (i) simulation
  of the clone machine by an `OCode` (or TM2, via
  `TM2SimByOCode`) checker on `Nat.pair c.1 c.2` inputs;
  (ii) a polynomial fuel bound in `c.1 + c.2` (the clone bound
  is in `n`, guarded by encoding length `<= 2^(n^eps)`; the
  conversion is part of the lemma, not a consequence stated
  upstream); (iii) agreement of `Qb` with satisfiability of
  the circuit decoded from the cost pair. No instance of the
  coding lemma is claimed here.
- B4 (`status`: `RichPad beta` or code-only separated):
  NOT discharged. The endpoints state no clock of either form;
  `beta` candidates from clone `size`/`topDepth` would still
  need the B1 equality above before B4 even applies.
- The `NQuasiP` separation discharges NO `BridgeData` field:
  it is an external language statement. It is carried here as
  `NQuasiPSeparationHyp` for citation completeness only.

Attribution: `CheckerOf` and `tmConstructivePoly_of_checkerOf`
replay `BridgeTransferShadow.lean` lines 940-959 (not imported;
shadow files are compiled standalone against `SlotIIAtom`).
`TMConstructivePoly` is `SlotIIAtom.lean` line 3055. The Tier A
shape in the sister `lean/FrontierTierShadow.lean`
(`AccThrDeciderHyp` there, over a single abstract `Circ`) is a
purer port; the shape here differs by keeping the clone's
per-`m,d` quantifiers, the `Sigma n, Circ n` domain, the
encoding-length guard, and the clone-model computability field
as an abstract predicate parameter, because this room's task is
the port mapping, not the tier inventory.
-/

namespace FrontierPortShadow

open SlotIIAtom

/-! ## 1. ACC0-THR decider replay (named hypothesis) -/

/-- Replay shape of the clone `exists_accThrSAT_decider`
(ThrSAT.lean:761): for every modulus `m` and top-depth bound
`d`, constants `0 < eps < delta < 1`, `0 < c0`, a decider on
`Sigma n, Circ n` with a clone-model computability predicate
(the abstract parameter `CompInO`, standing for
`ComputableInOWithOutput ... encBool T S`), correctness under
the depth and encoding-length guards, and the runtime bound
`(T c : Real) <= M * 2^(n - c0 * n^delta) + M`. The modulus `m`
has no abstract field here because `evalSat` folds it (clone
side: `c.2.eval m x 0`); the quantifier positions match the
clone exactly. DECISION only: no counting field, matching the
clone's open #SAT note. CONDITIONAL: no instance claimed. -/
structure AccThrDeciderHyp (Circ : Nat → Type)
    (evalSat : ∀ {n : Nat}, Circ n → (Fin n → Bool) → Bool)
    (topDepth encLen : ∀ {n : Nat}, Circ n → Nat)
    (CompInO : ((Σ n, Circ n) → Bool) → ((Σ n, Circ n) → Nat)
      → ((Σ n, Circ n) → Nat) → Prop) where
  exists_decider : ∀ _m d : Nat, ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : (Σ n, Circ n) → Bool) (T S : (Σ n, Circ n) → Nat),
      CompInO decideSAT T S ∧
      (∀ c : Σ n, Circ n, topDepth c.2 ≤ d →
        (encLen c.2 : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
        (decideSAT c = true ↔ ∃ x : Fin c.1 → Bool, evalSat c.2 x = true)) ∧
      ∃ M : Nat, ∀ c : Σ n, Circ n, topDepth c.2 ≤ d →
        (encLen c.2 : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M

/-- CONDITIONAL derivation from the named Tier A field only:
the clone-shaped existential, at given `m d`. Asserts no actual
decider in the clone model or ours. -/
theorem accThrDecider_conditional {Circ : Nat → Type}
    {evalSat : ∀ {n : Nat}, Circ n → (Fin n → Bool) → Bool}
    {topDepth encLen : ∀ {n : Nat}, Circ n → Nat}
    {CompInO : ((Σ n, Circ n) → Bool) → ((Σ n, Circ n) → Nat)
      → ((Σ n, Circ n) → Nat) → Prop}
    (H : AccThrDeciderHyp Circ evalSat topDepth encLen CompInO) (m d : Nat) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : (Σ n, Circ n) → Bool) (T S : (Σ n, Circ n) → Nat),
        CompInO decideSAT T S ∧
        (∀ c : Σ n, Circ n, topDepth c.2 ≤ d →
          (encLen c.2 : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (decideSAT c = true ↔ ∃ x : Fin c.1 → Bool, evalSat c.2 x = true)) ∧
        ∃ M : Nat, ∀ c : Σ n, Circ n, topDepth c.2 ≤ d →
          (encLen c.2 : ℝ) ≤ (2 : ℝ) ^ ((c.1 : ℝ) ^ ε) →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M :=
  H.exists_decider m d

/-! ## 2. NQuasiP separation replay (named hypothesis) -/

/-- Replay shape of ThresholdClass.lean:190
(`ACC0Thr := union over m <= 2 of AC0ModThr m`) over an abstract
per-modulus membership predicate. Definitional shadow only. -/
def ACC0ThrOf {Lang : Type} (memMod : Nat → Lang → Prop) (L : Lang) : Prop :=
  ∃ m ≤ 2, memMod m L

/-- Replay shape of the clone `not_forall_NQuasiP_mem_ACC0Thr`
(NQuasiPNotACC0Thr.lean:203), over abstract membership
predicates standing for `(L : Set (List Bool)) in NQuasiP
encBits` and `L in ACC0Thr`. CONDITIONAL: no instance claimed,
and no field of `BridgeData` is discharged by it. -/
structure NQuasiPSeparationHyp (Lang : Type)
    (inNQuasiP inACC0Thr : Lang → Prop) where
  not_forall : ¬ ∀ L : Lang, inNQuasiP L → inACC0Thr L

/-- CONDITIONAL derivation: under the named separation field,
the universal containment fails; equivalently some language is
in the abstract `NQuasiP` predicate and outside the abstract
`ACC0Thr` predicate (classical contraposition on the field). -/
theorem nQuasiPSeparation_conditional {Lang : Type}
    {inNQuasiP inACC0Thr : Lang → Prop}
    (H : NQuasiPSeparationHyp Lang inNQuasiP inACC0Thr) :
    ∃ L : Lang, inNQuasiP L ∧ ¬ inACC0Thr L := by
  by_contra hcon
  apply H.not_forall
  intro L hL
  by_contra hnot
  exact hcon ⟨L, hL, hnot⟩

/-! ## 3. Bridge B3 checker replay and the exact coding lemma -/

/-- B3 checker shape, replayed verbatim from
`BridgeTransferShadow.CheckerOf` (lines 940-945), the unfolded
form of the `BridgeData.checker` field (line 226): an `OCode`
checker with polynomial fuel in `c.1 + c.2`, empty oracle,
`out = 0` iff `Qb c = true`. -/
def CheckerOf (Qb : Cost → Bool) : Prop :=
  ∃ (chk : OCode) (p : Polynomial Nat),
    ∀ c : Cost, ∃ (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q)
      ∧ (out = 0 ↔ Qb c = true)

/-- B3 into `TMConstructivePoly` for a carrier slot with this
`Qb` (replay of `BridgeTransferShadow.tmConstructivePoly_of_checkerOf`). -/
theorem tmConstructivePoly_of_checkerOf (S : SlotData)
    (h : CheckerOf S.Qb) : TMConstructivePoly S := by
  obtain ⟨chk, p, hchk⟩ := h
  exact ⟨chk, p, hchk⟩

/-- THE EXACT REMAINING CODING LEMMA for B3 (named, not
inhabited, not proved here): the clone decider of
`AccThrDeciderHyp` codes to an `OCode` checker of the bridge
`Qb`, packing (i) multi-tape-to-OCode simulation on
`Nat.pair` inputs, (ii) polynomial fuel in `c.1 + c.2`, and
(iii) `Qb`-versus-satisfiability agreement on decoded
circuits. A TM2 variant would route through
`TM2SimByOCode` (`SlotIIAtom` section 27) instead of (i)
directly; that substitution is a different named lemma, not
stated here. -/
structure AccThrDeciderToCheckerCoding (Circ : Nat → Type)
    (evalSat : ∀ {n : Nat}, Circ n → (Fin n → Bool) → Bool)
    (topDepth encLen : ∀ {n : Nat}, Circ n → Nat)
    (CompInO : ((Σ n, Circ n) → Bool) → ((Σ n, Circ n) → Nat)
      → ((Σ n, Circ n) → Nat) → Prop)
    (Qb : Cost → Bool) where
  code : AccThrDeciderHyp Circ evalSat topDepth encLen CompInO → CheckerOf Qb

/-- CONDITIONAL B3 transfer: from the named decider hypothesis
AND the named coding lemma, the bridge checker shape for `Qb`.
This is hypothesis composition only; it cites the clone
decider conditionally and claims no coding. -/
theorem checker_of_accThr_of_coding {Circ : Nat → Type}
    {evalSat : ∀ {n : Nat}, Circ n → (Fin n → Bool) → Bool}
    {topDepth encLen : ∀ {n : Nat}, Circ n → Nat}
    {CompInO : ((Σ n, Circ n) → Bool) → ((Σ n, Circ n) → Nat)
      → ((Σ n, Circ n) → Nat) → Prop}
    {Qb : Cost → Bool}
    (H : AccThrDeciderHyp Circ evalSat topDepth encLen CompInO)
    (K : AccThrDeciderToCheckerCoding Circ evalSat topDepth encLen CompInO Qb) :
    CheckerOf Qb :=
  K.code H

/-- CONDITIONAL B3 transfer at `TMConstructivePoly` grade:
the same two named hypotheses yield `TMConstructivePoly` of
any carrier slot with this `Qb`. -/
theorem tmConstructivePoly_of_accThr_of_coding {Circ : Nat → Type}
    {evalSat : ∀ {n : Nat}, Circ n → (Fin n → Bool) → Bool}
    {topDepth encLen : ∀ {n : Nat}, Circ n → Nat}
    {CompInO : ((Σ n, Circ n) → Bool) → ((Σ n, Circ n) → Nat)
      → ((Σ n, Circ n) → Nat) → Prop}
    (S : SlotData)
    (H : AccThrDeciderHyp Circ evalSat topDepth encLen CompInO)
    (K : AccThrDeciderToCheckerCoding Circ evalSat topDepth encLen CompInO S.Qb) :
    TMConstructivePoly S :=
  tmConstructivePoly_of_checkerOf S (checker_of_accThr_of_coding H K)

/-! ## 4. Bridge field discharge classification (this room) -/

/-- `BridgeData` fields, named for the mapping table. -/
inductive BridgeField where
  | b0Coding
  | b1Grounding
  | b2CostABool
  | b3Checker
  | b4Status
deriving DecidableEq, Repr

/-- Discharge grades available to the port: the clone endpoints
supply an encoding/eval shape only (`partialShapeOnly`), supply
nothing (`notDischarged`), or discharge the field only modulo
the named coding lemma of section 3 (`moduloNamedCodingLemma`). -/
inductive Discharge where
  | partialShapeOnly
  | notDischarged
  | moduloNamedCodingLemma
deriving DecidableEq, Repr

/-- The port mapping of section 3, as one citable function:
B0 and B1 get clone shapes (encoding; eval/topDepth/size)
without the retraction/`tmCost` equalities that constitute
those fields; B2 and B4 get nothing from the endpoints; B3
gets the decider modulo `AccThrDeciderToCheckerCoding`. -/
def accThrDischarge : BridgeField → Discharge
  | .b0Coding => .partialShapeOnly
  | .b1Grounding => .partialShapeOnly
  | .b2CostABool => .notDischarged
  | .b3Checker => .moduloNamedCodingLemma
  | .b4Status => .notDischarged

theorem accThrDischarge_b0 : accThrDischarge .b0Coding = .partialShapeOnly := rfl

theorem accThrDischarge_b1 : accThrDischarge .b1Grounding = .partialShapeOnly := rfl

theorem accThrDischarge_b2 : accThrDischarge .b2CostABool = .notDischarged := rfl

theorem accThrDischarge_b3 :
    accThrDischarge .b3Checker = .moduloNamedCodingLemma := rfl

theorem accThrDischarge_b4 : accThrDischarge .b4Status = .notDischarged := rfl

/-- The decider endpoint and the separation endpoint do not
land on the same bridge field: only B3 is coding-modulo, and
the separation discharges no field (section 2). Recorded as
the injectivity-free fact that `accThrDischarge` sends B3
exactly where the coding lemma lives. -/
theorem accThrDischarge_b3_ne_b2 :
    accThrDischarge .b3Checker ≠ accThrDischarge .b2CostABool := by
  decide

#print axioms accThrDecider_conditional
#print axioms nQuasiPSeparation_conditional
#print axioms tmConstructivePoly_of_checkerOf
#print axioms checker_of_accThr_of_coding
#print axioms tmConstructivePoly_of_accThr_of_coding
#print axioms accThrDischarge_b3_ne_b2

end FrontierPortShadow
