# Loop transfer_decomp_04 (Phase 2 fortify): T7-agree bound at clone instantiation; B1 transported alignment proved conditional + counterexamples showing both alignments necessary

DECIDES: (1) inhabitation of `DecodedSatAgreeHyp` (decomp_03 Sec. 12)
at the post-bump clone instantiation, with the mismatch to the
progAll witness named exactly; (2) disposition of the two B1
transport alignment equations recorded in loop_transfer_decomp_03
Sec. 1 (beta-on-encode, oracle read-off): proved conditional
forms, concrete counterexamples to unconditional forms, and the
transported B1 field at BridgeTransferShadow:212-214 shape.
HOURS: one census (TransferT4BindShadow Sec. 9 post-bump binding,
BridgeEquivShadow v4 instantiation lines), §§14-15 append, two
wrapper builds (one failed on decide-instance + destructuring
arity, fixed in-file).
PRIOR CASE: loop_transfer_decomp_03 (DecodedSatAgreeHyp exact
statement; B1 alignment equations recorded), loop_transfer_t4bind_03
(0514f07c: clone imported, tierAPinHypV3_postBump,
t4SepACC0Thr_postBump), loop_bridgeequiv_05 (7ae61d9b:
bridge_equiv_prog_instance_v4 zero hypotheses), bump 25de0394,
synthesis_verdict_02 (06d0f1a4).
ANALOGUE: t4bind G4 EvalSatAlignHyp (TransferT4BindShadow:645)
replayed as the alignment form; corroborates shape only.
LIMIT: no P=NP/P!=NP claim beyond the banked v4 conjuncts, no
lower-bound claim. This loop proves no new BridgeData instance;
progAll-witness T7-agree remains conditional on the named
cross-coding alignment. Scope label: P VS NP VERDICT chain,
Phase 2 bridge-witness gap item 1 (BridgeData/T7).

QUESTION (effect terms): post-bump, does T7-agree have an
inhabited instance, and does B1 transport from Nat-oracle
(progAll_tmCost_at_fuelOf) to transported-oracle form -- or are
the recorded alignment equations false/needing hypotheses?

DOMAIN CENSUS (actors: clone decider at v4.37, evalSatT
instantiation `cloneGuard9 ε₀ 0 ∧ evalRaw9 1`, DecodedSatAgreeHyp
over Cost, progAll witness parameters; currencies: kernel theorem
names in TransferDecompShadow Secs. 14-15, clone endpoint names):
- `exists_accThrSAT_decider` (imported, #check TransferT4BindShadow:816),
  `guardedShape9_of_clone`/`decider9_of_clone`
  (TransferT4BindShadow:876/889, replayed Sec. 14 here).
- `DecodedSatAgreeHyp`/`out_zero_iff_satOfCost` (decomp_03 Sec. 12).
- B1 shape BridgeTransferShadow:212-214; alignment eqs per
  loop_transfer_decomp_03 Sec. 1.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  Use here: T7-agree inhabitation consumes the decider instrument
  already returning post-bump (decider9_of_clone), not a fresh
  description of agreement.
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
  Use here: B1 alignments were in-closure terms (congrArg +
  funext) never assembled; both counterexamples below show the
  hypotheses are load-bearing, not budget noise. Cross-coding
  alignment (progAll Circ vs clone CircT9) is go-outside.
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."
  Use here: `ProgAllCloneAlignHyp` binds the cross-coding
  residual as an ordinary named term.

Triangulation of the header: triangulated (Fig 6/8/5).

## 1. T7-AGREE BINDING: INHABITED at clone instantiation

Mismatch found and handled (not faked): `DecodedSatAgreeHyp`
is over `Cost` with parameter `satOfCost : Cost → Prop`, while
post-bump `evalSatT` is over `CircT9`:
`fun c => cloneGuard9 ε₀ 0 c ∧ evalRaw9 1 c`
(tierAPinHypV3_postBump, TransferT4BindShadow:907-911). The
alignment iff between them is discharged at the defining
instantiation (`costDecodeAlignHyp_rfl`, Iff.rfl after pullback
along any `decodeCost : Cost → CircT9`); no ε₀ fake-rfl is used
(ε is quantified in every statement here).

Theorems (TransferDecompShadow Sec. 14, this loop):
- `decodedSatAgreeHyp_clone9 (decodeCost) (ε)`:
  DecodedSatAgreeHyp inhabited with
  `Qb := fun c => @decide (cloneGuard9 ε 0 (decodeCost c) ∧ evalRaw9 1 (decodeCost c)) (Classical.propDecidable _)`
  and satOfCost the same predicate. DISCHARGED.
- `clone_correctness_of_cost (decodeCost)`: witness decider from
  `decider9_of_clone 1 0` precomposed with decodeCost decides
  exactly decoded guarded clone SAT. DISCHARGED.
- `t7agree_clone9_instantiated`: any CheckerCodingDecomp at that
  Qb has `out c = 0 ↔ cloneGuard9 ε 0 (decodeCost c) ∧ evalRaw9 1 (decodeCost c)`
  (via out_zero_iff_satOfCost). DISCHARGED.
- Replays with attribution: CircT9/cloneGuard9/evalRaw9,
  GuardedDeciderShapeDep, accThrDecider_of_guardedDep,
  guardedShape9_of_clone, decider9_of_clone, EvalSatAlignHyp +
  evalSatAlignHyp_rfl (G4), accThrDecider_transport_evalSat
  (all TransferT4BindShadow Secs. 7/9).

Residual verbatim (progAll witness): `ProgAllCloneAlignHyp
CircP evalSatP ε` -- decodeCostC : Cost → CircT9,
decodeCostP : Cost → CircP,
`∀ c, evalSatP (decodeCostP c) ↔ cloneGuard9 ε 0 (decodeCostC c) ∧ evalRaw9 1 (decodeCostC c)`.
OPEN, not inhabited: no banked coding identification between
repo Circ (progAll) and clone AccThrCircuit exists. T7-agree at
the progAll witness is conditional on exactly this field;
at the clone instantiation it is unconditional (above).

## 2. B1 TRANSPORTED ALIGNMENT: proved conditional; both eqs false unconditional

Equation (i) beta-on-encode
`fuelOf (decode (progC c, 0)) = fuelOf c`:
- DISCHARGED conditional on decode_encode:
  `beta_on_encode_of_decode_encode` (congrArg). At the progAll
  witness decode_encode comes from Sec. 10's on-image
  construction conditional on CodingInjectiveHyp (loop_03).
- FALSE unconditional: `beta_on_encode_counterexample`
  (fuelOf=id, decode≡0, progC≡.zero, c=1: 0≠1, by decide;
  no axioms). So decode_encode is necessary.

Equation (ii) oracle read-off
`(fun n => O (decode (query, n))) = Onat`:
- FALSE unconditional: `oracle_align_counterexample`
  (constant oracles disagree; propext only).
- DISCHARGED conditional form (funext): hypothesis
  `horacle : ∀ O n, O (decodeC (query,n)) = OnatOf O n` in the
  theorem below. Weakest proved form is this funext alignment;
  a trace-weakened version (agreement only on inputs actually
  queried during evaluation) is strictly weaker and named here
  as the residual refinement, not proved (no OEvalnQ trace
  machinery replayed).

Transported B1 theorem (BridgeTransferShadow:212-214 shape):
`tm_grounded_of_exact_and_align` -- given decode_encode,
Nat-oracle exactness `hexact` (exact shape of
progAll_tmCost_at_fuelOf, BridgeEquivShadow:4331, abstracted at
witness params), horacle, and hcost (witness cost definition),
concludes ∀ O c, costO O c = tmCost (transported O)
(fuelOfC (decodeC (progC c, 0))) (progC c) 0, i.e. B1 with
beta := fuelOfC ∘ decodeC and encode c := (progC c, 0).
DISCHARGED conditional on the two named alignments; both shown
necessary by counterexample. No unconditional transported B1
for arbitrary decode/oracle is claimed (it is false).

## 3. DOPPLER FIELDS (Phase 2 label)

- T7-agree: N_before 1 named-open field -> N_after 0 open at
  clone instantiation + 1 named residual (ProgAllCloneAlignHyp,
  cross-coding). Net shift +1 closed (clone instance), +1 named
  residual made exact. Depth: statement stratum -> instantiation
  stratum. error_named: yes (Circ vs CircT9 mismatch).
- B1 transport: N_before 2 recorded equations (status unknown)
  -> N_after 0 unknown: both false unconditional (counterexamples
  kernel, no axioms), both discharged conditional; transported
  field theorem proved. Net shift +2 dispositions. Depth:
  equation stratum -> counterexample/conditional stratum.
  error_named: yes (decode_encode + horacle are the exact hyps).
- Combined: closed/disposed 3 terms, spawned 1 named residual
  (ProgAllCloneAlignHyp, pre-existing mismatch now exact).
  Residual fields verbatim: ProgAllCloneAlignHyp (above);
  CodingInjectiveHyp (loop_03, feeds decode_encode);
  horacle funext form (trace weakening open).

## 4. KERNEL

Wrapper (`lean-build-slot.ps1`, owner transfer-decomp) at v4.37
pins: BUILD-END EXIT=0. New theorems
(guardedShape9_of_clone, decider9_of_clone,
accThrDecider_of_guardedDep, evalSatAlignHyp_rfl,
accThrDecider_transport_evalSat, decodedSatAgreeHyp_clone9,
clone_correctness_of_cost, t7agree_clone9_instantiated,
beta_on_encode_of_decode_encode, beta_on_encode_counterexample,
oracle_align_counterexample, tm_grounded_of_exact_and_align):
standard trio / none / [propext]; 0 sorryAx. First build failed
on two in-file errors (decide instance at statement level --
fixed with explicit Classical.propDecidable; existential
destructuring arity in clone_correctness_of_cost -- fixed);
rebuilt green. Clone import added at file head (one line,
TransferT4BindShadow:3 lane); Sec. 13 (t7sim sister content)
untouched, append-only after it.

## 5. REFINED FRONTIER

1. ProgAllCloneAlignHyp: cross-coding identification
   Circ(progAll) <-> CircT9 (open; blocks progAll-witness
   T7-agree only, clone instance unconditional).
2. CodingInjectiveHyp (progAll) -> decode_encode -> B1 beta eq
   at witness (loop_03 term, unchanged).
3. horacle trace weakening (optional refinement of B1 hyp).
4. T7-sim fields (sister Sec. 13: StepsCodeField/OutCodeField OPEN).
No P=NP/P!=NP claim beyond banked v4 conjuncts; no lower-bound
claim. Sister files read only (TransferT4BindShadow replayed
with attribution, not imported).
