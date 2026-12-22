# Loop transfer_t7sim_01: T7-sim formalized (route (b) direct, step induction discharged conditional on named clone-step fields); T7-fuel composition discharged conditional on named bounds; T7-agree stated DEFERRED-TO-BUMP

DECIDES: the precise T7-sim statement in repo types over the clone
multi-tape decider (`exists_accThrSAT_decider`, ThrSAT.lean:761-771,
clone rev 4e305867 read-only) simulated by an OCode checker on
`Nat.pair c.1 c.2` inputs with output agreement on the SAT
predicate; route selection between the TM2 route (`TM2SimByOCode`,
SlotIIAtom:4252-4261) and direct OCode simulation; the poly-fuel
form of the simulation fuel; and the exact T7-agree residual.
HOURS: one clone-signature extraction, one TM2-statement match
check, one conditional step-induction + fuel-composition proof,
one serialized kernel build via the build-slot wrapper.
PRIOR CASE: loop_transfer_decomp_02 (fcc999e6: T7 decomposed into
enc DISCHARGED / sim OPEN / fuel statement forms / agree OPEN;
`checkerCoding_iff_decomp` exactness), loop_frontierport_01 (T7
statement, FrontierPortShadow:235-241), frontierlockstep_03
(READY-TO-BUMP NO; T2 pin bump pending).
ANALOGUE: the banked `TM2SimByOCode` instances
(`tm2SimByOCode_checkerTM2`, SlotIIAtom:4377-4413) — existential
OCode-at-poly-fuel shape, replayed as route comparison only.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound
claim, no unconditional simulation claim. All sim/fuel/agree
content is conditional on named fields; the fields are OPEN.
Scope label: P VS NP VERDICT chain T7 (B3/T7 interface).

QUESTION (effect terms): T7-sim was an open lump ("simulating the
clone multi-tape decider by an OCode checker"). What is its exact
statement in repo types, which route discharges its shape, and
what are the named residual fields?

DOMAIN CENSUS (actors: clone decider machine, OCode checker,
cost-pair encoding; currencies: kernel names in
lean/TransferDecompShadow.lean section 10, clone file:lines):
- Clone signature: `exists_accThrSAT_decider` (ThrSAT.lean:761-771);
  `ComputableInOWithOutput decideSAT (encAccThrCircuit 1) encBool
  T S` (ThrSAT.lean:765); `ComputableInOWithOutput` definition
  (ResourceBounds.lean:117-120); `MultiTapeMachine` transition
  table + `initialConfig` (Machine.lean:156-174).
- Banked TM2 statement: `TM2SimByOCode` (SlotIIAtom:4252-4261),
  `tm2Run` (SlotIIAtom:1673).
- Repo checker shape: `CheckerOf` (TransferDecompShadow section 9,
  replay of FrontierPortShadow:211-216); `CheckerCodingDecomp`.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  Use here: the step induction improves the one-step correspondence
  already stated in `CloneStepSimFields.step_code` into full-run
  simulation; it does not redescribe the clone machine.
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
  Use here: the one-step compiler field and the iterate-to-single
  field are go-outside terms (clone transition compilation is not
  in this repo's closure at current pins); the induction and the
  fuel composition were unreachable-at-budget in decomp_02 (terms
  present, not assembled) and are now assembled.
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."
  Use here: `CloneStepSimFields` / `IterateToSingleField` /
  `CloneToTM2Port` / `T7AgreeFields` bind T7-sim/fuel/agree
  residuals as ordinary named terms, each refusable by name.

Triangulation of the header: triangulated (Fig 6 improvement,
Fig 8 budget split, Fig 5 ordinary terms; low overlap).

## 1. T7-SIM STATEMENT AND ROUTE DECISION

Statement (`T7SimRuns`, section 10): there exist an OCode checker
`chk`, fuel and output functions with, for every cost `c`, a clone
run `cloneRun step k (init (encInput (decode c))) = some st'`
halting at `st'`, an OCode run
`OEvalnQ (fun _ => false) (fuel c) chk (Nat.pair c.1 c.2) =
some (out c, q)`, and agreement `out c = 0 ↔ haltOut st' = true`.
This is exactly the `runs` subfield of `CheckerCodingDecomp`
(section 9) with the clone run made explicit.

Route (a) check (`TM2SimByOCode`, SlotIIAtom:4252-4261): the
statement does NOT match the clone directly — machine
`Turing.BoolOracleFinTM2` vs general deterministic multi-tape
(`ComputableInTimeAndSpace` machine, ResourceBounds.lean:18-19,
117-120); input `enc : Cost → List (tm.Γ tm.k₀)` vs
`encAccThrCircuit 1 : (Σ n, AccThrCircuit n 1) ↪ List Bool`
(ThrSAT.lean:765); verdict `cfg.stk tm.k₁ = [z]` vs `encBool`
output. Route (a) therefore needs the named `CloneToTM2Port`
field (OPEN); the conditional bridge `checker_runs_of_tm2_port`
(port + banked `TM2SimByOCode` ⇒ checker runs) is discharged
glue. Route (b) direct simulation is taken as primary.

## 2. FIELDS: DISCHARGED VS NAMED

Discharged (kernel, conditional on the named fields):
- `cloneRun_iterCodeRun`: the one-step correspondence lifts by
  induction on `k` to full runs (`iterCodeRun` of step codes over
  `encode`d clone states).
- `t7sim_runs_of_fields`: `CloneStepSimFields` +
  `IterateToSingleField` ⇒ `∃ chk fuel out, T7SimRuns ...`.

Named OPEN fields (each one clone transition fact, quoted):
- F-init `init_code`: initial-configuration correspondence
  (`initialConfig`, Machine.lean:170-174).
- F-step `step_code`: one-step simulation of the transition
  table `tr` (Machine.lean:161-162) by `stepCodeRun` at fuel
  `B + x + 1`.
- F-halt `halt_iff`: halted output reading (`encBool`,
  ResourceBounds.lean:117-120).
- F-run `run_exists`: halting completeness
  (`ComputableInTimeAndSpace` computes `decideSAT`,
  ThrSAT.lean:765).
- F-iter `IterateToSingleField`: bounded `prec`-iteration
  compilation with fuel `fuelOf k x ≤ k * (B + x + 1)`.
- F-port `CloneToTM2Port.port_run` (route (a) alternative): OPEN.

Fuel (`t7fuel_poly_of_bounds` DISCHARGED conditional): given
`fuelOf k x ≤ k * (B + x + 1)` and the named run-length bound
`steps c ≤ r.eval (c.1 + c.2)` (OPEN field — flagged in-file:
the raw ThrSAT runtime `T` is exponential in `c.1`, so this is a
genuine obligation on the simulation cost measure, not a
consequence of the clone bound), the fuel is bounded by the
explicit polynomial `r * (C B + (X + 1)^2 + 1)` via `pair_le_sq`
(`Nat.pair_lt_max_add_one_sq`). So T7-fuel-instantiation is
discharged modulo exactly the two named bounds (iterate fuel
bound + run-length poly bound).

## 3. T7-AGREE PREP (DEFERRED-TO-BUMP)

`T7AgreeFields` states the agreement residual exactly:
`sim_out_iff_decider` (from T7-sim halt output),
`decider_correct` (clone correctness on the decoded circuit,
ThrSAT.lean:766-768 shape), `qb_iff_evalSat` (`Qb` vs decoded
`solveSat`) over an abstract `decode : Cost → CircT`.
`agree_of_fields` discharges the transitivity
`out c = 0 ↔ Qb c = true` conditional on the fields. The fields
bind T2 data (real `AccThrCircuit`/`eval`/`Qb` types) abstractly
and are labelled DEFERRED-TO-BUMP in-file: the T2 pin bump is
pending (frontierlockstep_03 READY-TO-BUMP NO). Nothing is faked
as discharged.

## 4. DOPPLER FIELDS

- T7-sim: N_before 1 open lump -> N_after: induction + runs glue
  DISCHARGED conditional; 6 named open fields (init/step/halt/
  run/iter/port). Net shift: statement stratum -> field stratum.
  Depth: coding-lemma stratum -> one-step/iteration strata.
  error_named: yes (each field quoted clone file:line; route (a)
  mismatch named exactly). ETA: unbounded until clone
  compilation formalized post-bump.
- T7-fuel-instantiation: N_before 1 open -> composition
  DISCHARGED conditional on 2 named bounds; explicit polynomial
  `r * (C B + (X+1)^2 + 1)` named. error_named: yes (run-length
  poly bound flagged against exponential raw `T`).
- T7-agree: N_before 1 open -> statement DISCHARGED conditional;
  fields DEFERRED-TO-BUMP (T2). error_named: yes.
- Combined loop: closed conditional glue 3 (induction runs,
  fuel composition, agree transitivity + TM2 bridge 4th);
  spawned 0 net new open lumps (fields replace lumps 1:1 with
  exact names). Weighted replay accounting unchanged in kind:
  sim/fuel/agree remain 3 formalization terms (decomp_02 Sec.3),
  now with internal field structure; no weight claimed closed
  unconditionally.

## 5. KERNEL

`powershell -ExecutionPolicy Bypass -File lean-build-slot.ps1
-Mode Run -Owner transfer-t7sim -Command "cd lean; lake env lean
TransferDecompShadow.lean"`: BUILD-END EXIT=0 (combined file
including the concurrent decomp_03 sibling sections still green).
Axiom prints: `cloneRun_iterCodeRun`, `t7sim_runs_of_fields`,
`pair_le_sq`, `t7fuel_poly_of_bounds`, `checker_runs_of_tm2_port`
depend on [propext, Classical.choice, Quot.sound];
`agree_of_fields` on no axioms; 0 sorryAx throughout.

## 6. REFINED FRONTIER

1. T2 lockstep landing (pin bump) — unblocks real `decode`/`Qb`
   binding for agree and the clone machine type for sim fields.
2. F-step/F-iter compilation (clone transition table to OCode
   step code + bounded iteration) — the go-outside sim content.
3. Run-length poly bound in the checker cost measure (fuel).
No P=NP/P!=NP claim, no lower-bound claim. Sister files and the
clone checkout read only.
