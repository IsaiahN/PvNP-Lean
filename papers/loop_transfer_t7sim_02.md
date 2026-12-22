# Loop transfer_t7sim_02: T7-sim fields discharged one by one — init/stepcode forms, Computes transport, prec-iteration compilation proved (quartic fuel; linear bound refuted in shape); residuals named exactly

DECIDES: per-field disposition of the section-10 named fields of
loop_transfer_t7sim_01 (e1b1d53c): `init_code`, `step_code`,
`halt_iff`, `run_exists`, `IterateToSingleField`, and the route-(a)
`CloneToTM2Port.port_run` (unchanged in kind this loop).
HOURS: one clone-source extraction pass (Machine.lean,
Configuration.lean, ResourceBounds.lean, ThrSAT.lean at rev
4e305867), one OCode prec-iteration proof, one serialized kernel
build via the build-slot wrapper (queued behind rehearsal/bump
activity per priority note).
PRIOR CASE: loop_transfer_t7sim_01 (e1b1d53c), loop_transfer_decomp_02
(T7 decomposition), loop_transfer_decomp_03 (same-file sections
10-12, done; this loop appends section 13 with no concurrent writer).
ANALOGUE: banked Partrec prec iteration (`evaln_prec_iterate`,
`evaln_prec_poly`, SlotIIAtom:3994-4106) — its `∀i` step hypothesis
is unsatisfiable for unbounded value sequences (guard), so the
OCode-grade iteration is proved directly here instead.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound claim.
Label: T7-sim thoroughness only — the v3-critical path does not
consume T7; nothing here advances the verdict chain.
Scope label: P VS NP VERDICT chain T7 (thoroughness, non-critical).

QUESTION (effect terms): loop_01 left five named fields (init,
step, halt, run, iterate). Which are discharged from clone source,
which are corrected in form, and what exactly remains open?

DOMAIN CENSUS (actors: clone `MultiTapeMachine`/`Cfg`/`Action`,
deterministic decider specialization, OCode `prec`/`comp` codes;
currencies: section-13 theorem names + clone file:lines):
- `MultiTapeMachine.tr` (Machine.lean:156-162), `initialConfig`
  (Machine.lean:170-174), `Config.step` tape part
  (Machine.lean:116-123), `Action.idle`/finite actions
  (Configuration.lean:39-59), `ComputableInOWithOutput`
  (ResourceBounds.lean:117-120), decider instance
  (ThrSAT.lean:761-771). Upstream `ComputableInTimeAndSpace` and
  `encBool` live upstream of the frontier checkout (not present);
  transported shapes are named as fields, quoted above.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  Use here: the prec iteration improves the already-returning
  `stepCodeRun`/`evaln_prec_succ_of` shapes into a full
  compilation theorem with explicit fuel, rather than a new
  description of the clone machine.
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
  Use here: the finite-table compiler and the effective-steps
  code are go-outside terms (not in this repo's closure at
  current pins); the prec iteration, base identity code, and
  Computes transports were unreachable-at-budget (banked pieces:
  `evaln_prec_succ_of` shape, `evaln_idCode`,
  `embed_evalnQ_fst_eq_evaln`, `OEvalnQ_mono`) and are now assembled.
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."
  Use here: `TransCodeField`, `InitCodeField`, `StepsCodeField`,
  `OutCodeField` bind each residual as an ordinary named term
  with the exact missing statement.

Triangulation of the header: triangulated (Fig 6 improvement,
Fig 8 budget split, Fig 5 ordinary terms; low overlap).

## 1. PER-FIELD DISPOSITIONS

### init_code — CORRECTED + transport DISCHARGED conditional
Abstract init form discharged: `cloneInitCfgR_state/_inputPos/
_output` (rfl; `initialConfig` Machine.lean:170-174).
The section-10 literal field (`encode (init ...) = Nat.pair c.1
c.2`) is a coding choice, not a clone fact; corrected field
`InitCodeField` (OPEN residual, verbatim in-file): an OCode init
code computing `encode (init (encInput (decode c)))` from
`Nat.pair c.1 c.2` — content is T2-dependent computability of
`decode`/`encInput`. Transport `iter_from_pair_of_initCode`
DISCHARGED (init code + `step_code` + clone run ⇒ pair-reachable
iteration).

### step_code — abstract step DISCHARGED; compilation NAMED-OPEN
Faithful deterministic replay discharged: `CloneCfgR`,
`CloneActionR` (Fin-3 moves), `cloneApplyR` (+ state/output
lemmas), `cloneStepOfR` (+ `cloneStepOfR_none` halt form),
`cloneTrDomain_finite`, `cloneActionR_finite`
(mirrors Configuration.lean:51-59).
Residual `TransCodeField` (OPEN, verbatim): ∃ OCode step code +
constant B simulating every `cloneStepOfR` transition on
encodings at fuel `B + x + 1`. Missing lemma: generic
finite-table → Partrec compiler with that fuel bound (banked
`eqCode` covers single equality only, SlotIIAtom:4476,4813).
Breaker components (absent for the deterministic decider, would
break single-step form if present): (i) non-identity `Choose`
fair-coin table (Machine.lean:31-32); (ii) oracle `query`
actions/channel buffers (Machine.lean:67-68,120-139);
(iii) unbounded tape contents inside `encode cfg` — decode
within `B + x + 1` fuel is the encoding-dependent content.

### halt_iff + run_exists — transport DISCHARGED conditional
`ComputesShape` named (transported ResourceBounds:117-120 /
ThrSAT:765 statement; upstream definition not in frontier tree).
`run_exists_of_computes` DISCHARGED. `halt_iff_of_computes`
DISCHARGED conditional on `ComputesShape` + `encOut true ≠ encOut
false`. Assembly `cloneStepSimFields_of_computes` DISCHARGED
conditional on named parts + output-reading field `hread`
(OPEN residual verbatim: `outOfCode ∘ encode` reads
`outputOf = encOut true` at halted states).

### IterateToSingleField — prec compilation DISCHARGED; two residuals named; linear bound corrected
Proved: `oevalnQ_input_le` (guard measure), `oevalnQ_prec_zero_of`,
`oevalnQ_prec_succ_of` (base value discarded — `_base`),
`oevalnQ_comp_of`, `iterCodeRun_eq_iterate`,
`precStep_of_stepCodeRun` (cg := comp chkStep (comp right right)
construction), `base_id_embed_idCode` (banked `evaln_idCode` via
`embed_evalnQ_fst_eq_evaln`), `oevalnQ_prec_iterate` (induction,
fuel `(m+1) * (((X+1)^2+1)^2 + B + X + 4)`, `X = s+k+E+3`, given
run encode bound `hE`), `prec_single_of_fields` (single checker
assembly).
Obstruction proved: `prec_fuel_ge_pair` — prec fuel exceeds
`Nat.pair s k` (top guard), so section-10's linear bound
`k * (B + x + 1)` is the wrong shape for prec compilation; the
corrected bound is polynomial (quartic in codes).
Residuals (OPEN, verbatim in-file): `StepsCodeField` (effective
run length `stepsOf` computed from pair input — choice-based
`kOf` is not effective) and `OutCodeField` (`outOfCode`
computed by an OCode). `CloneToTM2Port.port_run`: unchanged
NAMED-OPEN (route-(a) alternative, loop_01).

## 2. DOPPLER FIELDS

- init: N_before 1 lump -> abstract init DISCHARGED (3 rfl
  lemmas) + corrected field NAMED-OPEN + transport DISCHARGED.
  error_named: yes (literal-field flaw named).
- step: abstract step/halt/finiteness DISCHARGED (6 theorems);
  compilation NAMED-OPEN (`TransCodeField` verbatim + 3 breaker
  components). Depth: transition-table stratum -> compiler stratum.
- halt/run: transports DISCHARGED conditional on `ComputesShape`
  (NAMED) + `hread` (NAMED). error_named: yes.
- iterate: compilation DISCHARGED conditional on `hE` +
  `StepsCodeField` + `OutCodeField` (all named); linear fuel
  bound refuted in shape, quartic bound banked. Net: 1 open lump
  -> 0 open lumps conditional, 3 named residuals.
- Combined loop: closed conditional 3 transports/compilations
  (init transport, Computes assembly, prec iteration+assembly);
  spawned 0 net new lumps (residuals replace fields 1:1).
  Weighted replay accounting unchanged: sim/fuel/agree remain
  formalization terms; T7-sim now has internal discharged
  compilation modulo 5 named residuals (TransCode, InitCode,
  ComputesShape, hread, StepsCode+OutCode counted as iterate
  pair). ETA: post-bump, with T2 data + finite-table compiler.

## 3. KERNEL

`powershell -ExecutionPolicy Bypass -File lean-build-slot.ps1
-Mode Run -Owner transfer-t7sim -Command "cd lean; lake env lean
TransferDecompShadow.lean"`: BUILD-END EXIT=0 at the v4.37 pins
(SlotIIAtom first rebuilt via wrapper `lake build SlotIIAtom`,
6731 jobs EXIT=0 after the lockstep bump invalidated oleans).
Axiom prints: section-13 theorems depend on
[propext, Classical.choice, Quot.sound] or subsets/none
(`cloneInitCfgR_state`, `run_exists_of_computes` none;
`halt_iff_of_computes` propext); 0 sorryAx throughout.

## 4. REFINED FRONTIER

1. T2 pin bump landing — real `decode`/`encInput`/`Qb` types for
   InitCode/StepsCode/ComputesShape instantiation.
2. Finite-table compiler lemma (TransCodeField) — the go-outside
   step compilation.
3. Effective steps bound (StepsCodeField) — replaces choice-based
   run length; interacts with the fuel run-length bound of loop_01.
No P=NP/P!=NP claim, no lower-bound claim. Clone checkout and
sister sections read only.
