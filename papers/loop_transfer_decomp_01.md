# Loop transfer_decomp_01: unbundling htransfer (AccThrSepTransferHyp) into named subterms T1-T7, with the GAP_LAZY_GENERAL_V3 scope decision

DECIDES: the field-by-field decomposition of the single remaining
bridge term `htransfer` in `bridge_equiv_prog_instance_v3`, each
subterm classified discharged / replayable / open-lean /
open-external with file:line citations; the weighted subterm count
replacing N=1; the statement-level discharges proved now in
`lean/TransferDecompShadow.lean`; and the scope decision on
`GAP_LAZY_GENERAL_V3` (progAll-sufficient vs arbitrary-coding-required).
HOURS: one census pass (BridgeEquivShadow sections 1, 8, 12, 15-17;
BridgeTransferShadow BridgeData and MinBridgeData fields;
FrontierTierShadow Tier A/B fields; FrontierPortShadow coding
lemma), one standalone shadow file, one serialized kernel build.
PRIOR CASE: loop_bridgeequiv_04 (56b76be4), loop_frontierport_01,
loop_frontierlockstep_01, loop_doppler_retro_01 (c876da32, gauge
motivation: htransfer rate 0 over loops 01-04, dominant term).
ANALOGUE: `ThrThrLowerHyp.transfer` (FrontierTierShadow Tier B,
same field shape at the THR-THR tier) corroborates the shape only.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound, no
unconditional separation claim. Conditional labels preserved
verbatim. Scope label: P VS NP VERDICT chain items B4/B3 interface.

QUESTION (effect terms): `htransfer` is one named hypothesis
carrying the whole Williams-method content of the bridge chain,
with measured closure rate 0. What are its actual subterms, which
are already discharged or replayable from banked results, which
are formalizable in-repo, and which need outside mathematics or
text? Separately: does any field in the chain require fuel
packaging for arbitrary exact codings (GAP_LAZY_GENERAL_V3), or
does the banked progAll class suffice?

DOMAIN CENSUS (actors: one transfer field, one decider hypothesis,
one separation predicate, one sibling coding lemma, one scope
question; currencies: verbatim field statements with file:line,
banked theorem names, kernel outcomes):
- `AccThrSepTransferHyp` (BridgeEquivShadow.lean:121-125): the
  term being decomposed.
- `AccThrDeciderHyp` (BridgeEquivShadow.lean:107-113), input of
  the field; `SepACC0Thr` (BridgeEquivShadow.lean:80-82), output.
- Clone endpoints (read-only sister clone, quoted in
  FrontierPortShadow.lean:28-56): `exists_accThrSAT_decider`
  (ThrSAT.lean:761-771) and `not_forall_NQuasiP_mem_ACC0Thr`
  (NQuasiPNotACC0Thr.lean:203-204).
- `AccThrDeciderToCheckerCoding` (FrontierPortShadow.lean:235-241):
  sibling B3 field sharing the decider premise.
- B1 fields: `BridgeData.tm_grounded`
  (BridgeTransferShadow.lean:212-214), `MinBridgeData`
  grounded field (BridgeEquivShadow.lean:199-203),
  `GAP_LAZY_GENERAL` (BridgeEquivShadow.lean:3443-3449),
  `GAP_LAZY_GENERAL_V2` (3860-3867), `GAP_LAZY_GENERAL_V3`
  (4405-4423), progAll slot (4331-4366).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  Use here: decomposition is built from the fields already
  returning in the banked files (guard form, separation form,
  coding-lemma form), not from a description of the Williams proof.
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
  Use here: separates subterms already in the closure (clone
  theorems formalized upstream, replay priced by the lockstep
  landing) from subterms needing outside mathematics or text
  (hierarchy step content, B3b primary text).
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already written."
  Use here: each decomposed piece is bound as an ordinary named
  term (`HierarchyStepHyp`, `GuardedDeciderShape`,
  `CheckerCodingHyp` in the new shadow file), refusable by name.

Triangulation of the header: triangulated (three distinct lines,
low overlap).

## 1. THE FIELD, VERBATIM

`lean/BridgeEquivShadow.lean:121-125`:

```
structure AccThrSepTransferHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) where
  transfer : AccThrDeciderHyp CircT inputLen evalSat →
    SepACC0Thr Lang memNQuasiP memACC0Thr
```

There is exactly ONE field, `transfer`. The structure carries no
other field; the whole unbundling below is therefore a
decomposition of this single implication, classified piece by
piece. Its input and output, verbatim:

Input, lines 107-113 (`AccThrDeciderHyp`):

```
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
      (∀ c, decideSAT c = true ↔ evalSat c) ∧
      ∃ M : Nat, ∀ c,
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M
```

Output, lines 80-82 (`SepACC0Thr`):

```
def SepACC0Thr (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNQuasiP L → memACC0Thr L
```

Consumers in-file: `sepACC0Thr_of_tierA` (lines 135-142) and
`not_tierA_of_not_sep` (lines 147-154) are pure applications of
the field; both are DISCHARGED-IN-FILE as glue. The combined
theorems `bridge_equiv_prog_instance_v3` (lines 4501-4503) carry
`htransfer` as hypothesis and conclude `SepACC0Thr` (line 4509)
with no other use of its content.

## 2. SUBTERM DECOMPOSITION T1-T7

Decomposition basis: the Williams-method steps named in the
sister mapping (FrontierTierShadow.lean:472-500, steps 1-4:
simulation, fast SAT, hierarchy contradiction, target language),
plus the guard/runtime conversion that the abstract shapes force,
plus the FrontierPort coding lemma as sibling. Each implication
step of `transfer`'s proof (in the clone, the proof of
`not_forall_NQuasiP_mem_ACC0Thr`) is one subterm.

### T1 Guard transport (clone guarded decider -> abstract shape)

Statement: the clone decider's correctness/runtime hold only
under guards (`c.2.topDepth ≤ d`, encoding length
`≤ 2^(n^ε)`, FrontierPortShadow.lean:146-151); the abstract
`AccThrDeciderHyp` is unguarded. Transport = fold the guard into
the satisfiability predicate.
Classification: DISCHARGED-IN-FILE (statement level, this loop):
`guarded_runtime_on_guard` in TransferDecompShadow.lean proves
the guarded decider gives the guarded satisfiability predicate
with on-guard runtime. Honest residue, stated in the proof: no
unconditional off-guard bound exists from a guarded decider, so
the guard must be carried into `evalSat`; anyone claiming the
unguarded abstract decider directly from the clone shape owes
exactly this folding. Difficulty: engineering. Comparable
closure: the guard folding is the same shape discharged by
`accThrDecider_conditional` (FrontierPortShadow.lean:156-171,
extraction at given m d from the named field).

### T2 Clone decider binding (exists_accThrSAT_decider -> in-repo AccThrDeciderHyp)

Statement: the clone theorem (ThrSAT.lean:761-771, quoted
FrontierPortShadow.lean:28-44) supplies the decider over
`AccThrCircuit` types with `ComputableInOWithOutput`; binding it
to the in-repo abstract field (the `decider` field of
`TierAPinHypV3`, BridgeEquivShadow.lean:4479) is the port step.
Classification: REPLAY-ABLE from banked sister results: the
merged-graph scratch build resolves the endpoint
(frontierlockstep_01, ThrCheck EXIT=0, 9705 jobs, both endpoints
resolve). In-repo landing = the v4.37.0 lockstep bump plus clone
binding; not discharged in this repo. Difficulty: engineering
(priced landing, scheduled not attempted in-repo). Effort: 1 loop
once a serialized build window is assigned (doppler_retro_01 Part
2, B3a gauge). Note: T2 is largely the htierA `decider` field,
not htransfer-internal; it is listed because `transfer`'s proof
must consume a decider of this provenance.

### T3 Simulation content (inside the clone decider)

Statement: the simulation step (Jukna sec. 12.7.1 Thm 12.27
shape, FrontierTierShadow.lean:472-480: ACC0 circuits efficiently
simulated by symmetric depth-2 circuits) is inside the proof of
`exists_accThrSAT_decider`, not a separate named field anywhere.
Classification: REPLAY-ABLE from the clone once imported
(the clone formalizes it); OPEN-LEAN de novo (formalization,
weeks). No in-repo proof exists and none is claimed. Difficulty:
formalization (replay route) / research (de novo route).

### T4 Hierarchy contradiction step

Statement (bound here as `HierarchyStepHyp` in
TransferDecompShadow.lean): under the abstract decider
hypothesis, the universal containment
`∀ L, memNQuasiP L → memACC0Thr L` is contradictory. This is the
nondeterministic-time-hierarchy step (fast SAT + containment
would give subexponential nondeterministic decisions for a
hierarchy language, contradicting the hierarchy theorem).
Classification: OPEN-EXTERNAL content, formalized upstream in the
clone (`not_forall_NQuasiP_mem_ACC0Thr`, NQuasiPNotACC0Thr.lean:
203-204), hence REPLAY-ABLE post-lockstep; OPEN-LEAN de novo.
This is the irreducible research-weight core of `transfer`:
`transfer_iff_hierarchyStep` (this loop, kernel) proves the
field is logically equivalent to T4 alone over the abstract
decider hypothesis, so no hidden remainder exists beyond T4 once
T1-T3 supply the decider. Difficulty: research (content) /
formalization (replay). Comparable closure: none in-repo; the
clone closure is the evidence (frontierlockstep_01 ThrCheck).

### T5 Separation-witness extraction

Statement: `SepACC0Thr` iff `∃ L, memNQuasiP L ∧ ¬ memACC0Thr L`.
Classification: DISCHARGED-IN-FILE: `sep_iff_exists` in
TransferDecompShadow.lean (this loop), same logic as sister
`nQuasiPSeparation_conditional` (FrontierPortShadow.lean:194-202).
Only the extraction is discharged; constructing the hard
language is T4 content. Difficulty: engineering (closed).

### T6 Runtime/guard conversion

Statement: convert the clone runtime bound
`M * 2^(n - c₀ * n^δ) + M` under the encoding-length guard
(FrontierPortShadow.lean:149-151) to the abstract bound in
`inputLen` (BridgeEquivShadow.lean:112-113), including the
exponent-saving arithmetic. Classification: OPEN-LEAN,
formalization-scale; the saving-sign fragment is
DISCHARGED-IN-FILE here (`saved_exponent_le`:
`n - c₀ * n^δ ≤ n` for `c₀ ≥ 0`, via `Real.rpow_nonneg`). The
full conversion (guard elimination for the input-length measure,
constants `ε<δ<1` bookkeeping) remains. Effort estimate: 1-2
loops of real-arithmetic formalization. Comparable closure:
runtime-shape formalizations banked at Tier B
(`CappRuntimeShape`, FrontierTierShadow.lean:230-233, shape only).

### T7 AccThrDeciderToCheckerCoding (sibling, not a sub-field)

Statement (FrontierPortShadow.lean:235-241): the clone decider
codes to a bridge `CheckerOf Qb` (OCode checker, polynomial fuel
in `c.1 + c.2`, `out = 0 ↔ Qb c = true`), packing (i) simulation
of the clone multi-tape machine by an OCode/TM2 checker on
`Nat.pair` inputs, (ii) polynomial fuel bound, (iii) `Qb` vs
satisfiability agreement on decoded circuits.
Overlap with htransfer (explicit): `AccThrSepTransferHyp` mentions
no checker, `OCode`, fuel, or `Qb` (lines 121-125). T7 and
htransfer share exactly one premise, the decider hypothesis
(T2), and differ in conclusion (`CheckerOf Qb` feeding B3 vs
`SepACC0Thr` feeding the separation conjunct). T7 is therefore
counted as a sibling subterm of the bridge chain, not as a part
of htransfer proper.
ProgAll replay check (asked in the brief): `progAll_tmCost_at_fuelOf`
(BridgeEquivShadow.lean:4331-4334) and
`progAllBridgeSlot_tm_grounded` (4361-4366) discharge OCode
evaluation of progAll-coded Circ at input 0 with explicit fuel
`fuelOf c`. This does NOT discharge any component of T7:
T7(i) simulates a different machine (clone `ComputableInOWithOutput`
multi-tape decider, not a progAll-coded Circ), T7(ii) needs
polynomial fuel in `c.1 + c.2` for a cost-pair input (fuelOf is a
Circ-side clock, not a polynomial in the cost sum), and T7(iii)
needs `Qb`-agreement for decoded circuits (progAll gives
evalC-query agreement, not checker agreement). The only shared
shape is "OCode evaluation converges at an explicit fuel", which
is an analogy, not a discharge. Classification: OPEN-LEAN,
formalization. Glue discharged: `checker_of_coding` in
TransferDecompShadow.lean (abstract `CheckerOfQb` parameter;
sister concrete form `checker_of_accThr_of_coding`,
FrontierPortShadow.lean:247-256, already DISCHARGED-IN-FILE
there).

## 3. CLASSIFICATION TABLE AND WEIGHTED COUNT

| term | statement (short) | classification | difficulty | closure evidence |
|---|---|---|---|---|
| T1 guard transport | guarded clone decider to guarded abstract shape | DISCHARGED-IN-FILE (this loop, statement level) | engineering | `guarded_runtime_on_guard` here; sister shape FrontierPortShadow:156-171 |
| T2 clone decider binding | `exists_accThrSAT_decider` to in-repo `decider` field | REPLAY-ABLE (clone, scratch-verified) | engineering | frontierlockstep_01 ThrCheck EXIT=0, both endpoints resolve |
| T3 simulation content | SYM/depth-2 simulation inside clone decider proof | REPLAY-ABLE (clone) / OPEN-LEAN de novo | formalization (replay) | FrontierTierShadow:472-480 mapping; no in-repo proof |
| T4 hierarchy step | decider + containment to False (`HierarchyStepHyp`) | OPEN-EXTERNAL content, clone-formalized; REPLAY-ABLE post-lockstep | research content / formalization replay | clone NQuasiPNotACC0Thr:203; equivalence `transfer_iff_hierarchyStep` here |
| T5 witness extraction | Sep iff exists separating language | DISCHARGED-IN-FILE (this loop) | engineering (closed) | `sep_iff_exists` here; FrontierPortShadow:194-202 |
| T6 runtime/guard conversion | clone bound to abstract bound in inputLen | OPEN-LEAN (saving fragment discharged here) | formalization, est. 1-2 loops | `saved_exponent_le` here; Tier B shape FrontierTierShadow:230-233 |
| T7 checker coding (sibling) | decider to CheckerOf Qb | OPEN-LEAN | formalization | glue discharged FrontierPortShadow:247-256 and here; progAll does NOT discharge (Sec. 2, T7) |

Counts: htransfer proper = T1-T6. Classification counts:
DISCHARGED-IN-FILE 2 (T1 statement-level guarded form, T5; plus
glue equivalence and contrapositive), REPLAY-ABLE 3 (T2,
T3-replay, T4-replay), OPEN-LEAN 1 (T6 remainder), OPEN-LEAN
sibling 1 (T7). Newly discharged this loop: T1, T5, the
T4-transfer exactness equivalence, T6 saving fragment, T7 glue
in abstract form.

Weighted N (engineering=1, formalization=3, research=9). Remaining
htransfer-proper: T2(1) + T3(3 replay / 9 de novo) + T4(9 content /
3 replay) + T6(3). Replay route total 10; content-weighted total
16; de novo formalization of T3+T4 both research gives 22+. The
range is reported, not a point: the lockstep landing decision
moves T3/T4 between routes, and that landing is itself T2.

Excluded non-subterms (not double-counted): B3b primary text and
Thm 1.1/1.2 formalization (`ThrThrLowerHyp.transfer`,
FrontierTierShadow.lean:280-281) are Tier B analogues, not
subterms of the Tier A field; class OPEN-EXTERNAL (primary text
unfetched, doppler_retro_01 Part 2 B3b gauge). B3c/TC0
(`Tc0OpenHyp`, FrontierTierShadow.lean:319-320) is likewise not
a subterm of htransfer.

## 4. SCOPE DECISION: GAP_LAZY_GENERAL_V3 is OPTIONAL-SCOPE (progAll suffices)

VERDICT: SUFFICIENT. No field in the bridge chain requires fuel
packaging for arbitrary exact codings, and `GAP_LAZY_GENERAL_V3`
has no consumer in the v3 chain. bridgecoding_19's V3 work is
therefore OFF the critical path for the B4/B3 interface under the
fields as stated.

Evidence, field by field:

1. The combined v3 theorem does not hypothesize V3.
`bridge_equiv_prog_instance_v3` (BridgeEquivShadow.lean:4497-4512)
has hypotheses exactly `htierA` (4501) and `htransfer` (4502-4503);
its proof term is `bridge_equiv_prog_instance htierA.decider
htransfer` (4512). Neither `GAP_LAZY_GENERAL_V3` nor
`GAP_LAZY_GENERAL_V2` occurs. A grep census of BridgeEquivShadow
finds V3 only at its definition (4405) and in
`gap_v2_of_progAll_and_v3` (4429-4431), whose consumer is nothing:
`gap_v2_imp_gap` (3870-3871) merely projects V2. No theorem in the
file takes V2 or V3 as a hypothesis to produce a bridge verdict.

2. The B1 fields quantify over one fixed coding, not all codings.
`BridgeData.tm_grounded` (BridgeTransferShadow.lean:212-214)
quantifies over `O` and `A : B.Alg` for the given `B` with its own
fixed `encode`/`decode`/`beta` (lines 200-208). `MinBridgeData`'s
grounding field (BridgeEquivShadow.lean:199-203) is likewise
for-all `O A` for that structure's fixed coding. Supplying an
instance needs ONE witness coding satisfying the field;
universality over coding families is nowhere quantified.

3. `GAP_LAZY_GENERAL` is existential and progAll discharges it.
Definition (BridgeEquivShadow.lean:3443-3449): `∃ progG, ∀ c O
acode, ∃ F, OEvalnQ ... = some (...)`. Discharge (4395-4397):
`gap_lazy_general_of_progAll` with witness `CircReplay.progAll`
at `F = fuelOf c` via `progAll_evalAt_fuelOf`. V3's second
conjunct (4413-4423: for-all-coding exact implies exists beta,
tmCost identity) is strictly stronger and uninvoked.

4. The progAll slot discharges the tm_grounded shape for its class.
`progAll_tmCost_at_fuelOf` (4331-4334): `tmCost O (fuelOf c)
(progAll acode c) 0 = (fuelOf c, (evalC ...).2.1)` for every Circ,
oracle, acode; packaged as `ProgAllBridgeSlot` (4344-4348) with
`beta := fuelOf` (4351-4353), projection
`progAllBridgeSlot_tm_grounded` (4361-4366). This is the B1
tm_grounded shape (compare BridgeTransferShadow:212-214 modulo
transported-oracle/encode-pair packaging of a full BridgeData).

Caveat, precisely scoped (not a V3 requirement): progAll alone
does not give a `BridgeData` instance. Remaining gaps are about
the progAll witness itself, not arbitrary codings: B0 global
retraction `encode_decode` (BridgeTransferShadow:203; prog global
form refuted sister-side, BridgeEquivShadow:3469, so the on-image
variant at :3486 is the usable form, already discharged for the
concrete instance via `progMinBridgeOnImage`, usage :3739-3756),
B2 `costA_bool` (BridgeTransferShadow:216-217), B3 `checker`
(:226-230, i.e. T7), B4 `status` RichPad at `beta = fuelOf`
(:233-234), frozen-beta obstruction (BridgeEquivShadow:4378).
None needs mod-k uniformity (BridgeEquivShadow:3861-3867) or
∀-coding fuel packaging. If a future room strengthens a field to
quantify over all exact codings, that is a new demand from that
strengthening, not a requirement of the banked fields.

Rate note: V3 rate is 0 in its one loop of existence
(bridgeequiv_04). Reclassified OPTIONAL-SCOPE, it leaves the
critical path; the B1 remainder on the path is the progAll-class
BridgeData instantiation list in the caveat above.

## 5. DOPPLER FIELDS (this loop)

Per watson/instructions.txt:18 (named open terms before/after,
closed minus spawned net shift, zoom depth, error_named).

- N_before = 1 (htransfer as one unbundled named term; rate 0 over
  bridgeequiv loops 01-04 per doppler_retro_01 Part 2 B4 gauge).
- N_after = 6 htransfer-proper subterms T1-T6 (engineering,
  engineering, formalization, research, engineering,
  formalization) + 1 sibling T7 (formalization) counted
  separately. Open after this loop: T2, T3, T4, T6-remainder,
  T7 (5 terms; htransfer-proper weighted 10 replay-route / 16
  content-weighted; T7 adds 3).
- Net shift: closed 2 subterms (T1 guarded form, T5) + exactness
  glue + T6 fragment; spawned 5 newly named refined terms. Count
  signal 1 -> 5 open (redshift by construction of unbundling);
  specificity signal maximal (every open term named with route).
  Disagreement located: equal-weight counting was the error
  (doppler_retro_01 diagnosis), corrected here by weights.
- Depth: implication-field stratum to proof-step stratum.
- error_named: yes. Binding failing term: T4
  (`HierarchyStepHyp.step`). ETA: unbounded de novo; replay route
  = T2 landing (1 loop engineering when scheduled) + T6 (1-2
  loops) + T7 formalization, assumption stated.

## 6. KERNEL

`lake env lean TransferDecompShadow.lean` from lean/: EXIT=0.
Axiom prints for `guarded_runtime_on_guard`,
`transfer_of_hierarchyStep`, `hierarchyStep_of_transfer`,
`transfer_iff_hierarchyStep`, `not_decider_of_not_sep`,
`sep_iff_exists`, `saved_exponent_le`, `checker_of_coding`,
`sep_of_guarded_and_hierarchy`: standard trio
[propext, Classical.choice, Quot.sound]; `engineering_subterms`:
no axioms. 0 sorryAx. Build notes disclosed: the first build
attempts hit transient olean read errors under concurrent sister
lean/lake load (systems contention, files confirmed present);
the successful build ran after a quiet-window check with the
file importing SlotIIAtom plus Mathlib's Pow.Real module, the
sisters' proven lane. No instance beyond the kernel-proved glue
is claimed.

## 7. REFINED FRONTIER

1. T2: land the lockstep bump in-repo, bind clone decider
(`TierAPinHypV3.decider`, BridgeEquivShadow:4479). Engineering.
2. T4: consume/formalize the hierarchy step; target statement
fixed exactly by `transfer_iff_hierarchyStep` here.
3. T6 remainder: full runtime/guard conversion (1-2 loops).
4. T7: checker coding lemma (formalization; B3 sibling).
5. B1 at BridgeData grade (off htransfer path): B0 scope, B2,
B4-RichPad at fuelOf for the progAll witness.
`GAP_LAZY_GENERAL_V3`: optional-scope, off critical path (Sec. 4).

No P=NP or P!=NP claim, no lower-bound claim, no unconditional
separation claim. Sister files read only.
