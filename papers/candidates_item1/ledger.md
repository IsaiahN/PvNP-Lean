# Item 1 candidate ledger

Design/shadow grade only. No existence claimed for any candidate.
Base HEAD at room launch: 97a9d5c7.

Scoping (binding, loops item1_03 onward): simultaneity of the seven
parts for ONE Q is RUN 1607/1610/1617 spec
(record/TETHER_VPVNP_TRANSFER_RECORD.md:24457, :24460, :24467);
phase-splitting is a SPEC CHANGE, not a reading of slot (ii). The
single global fuel is OUR modelling choice, not in RUN 1607, and the
pump exploits exactly that. Verdicts below are scoped: SIM = simultaneous
single-fuel (kills stand, kernel fact), V1/V2/V3 = phase variants.
Adjudicated (loop_labelling_watson_01/02): a per-code clock inside a
complete simultaneous one-Qb candidate is not phase-splitting under
RUN 1617, and RUN 1607 fixes no clock model (exhaustive search: no
banked clause fixes the bits coordinate; ALL PPT gives existence of
polynomial bounds, no canonical beta); N2/N3/N4 RUN 1607-original
labels are STILL-UNDECIDABLE-sharpened. Extension EXT-G adopted
2026-12-21 at user direction (loop_labelling_watson_03; beside
RUN 1607, not its text): under EXT-G+P-N2*/P-N3*/P-N4* each is
labelled FILLER-UNDER-EXTENDED-SPEC (N4 via P-N4* evaluator clause).

| id | shape | verdict | cause / note | date |
|---|---|---|---|---|
| C1 | counting/compression spectrum, fuel 3, false at (3,2) | KILL | pump lemma: (3,2) attained at empty oracle | 2026-12-21 |
| C2 | algorithmic-method shape (label only), fuel 4 | KILL | unbounded version fails bounded violators; bounded tinker killed by pump; method invisible to Qb | 2026-12-21 |
| C3 | self-reference/diagonal, fuel 5 | KILL | Qb sees only cost pair, collapses to a numeral; pump kills that numeral; OCode recursion theorem UNKNOWN | 2026-12-21 |
| C4 | algebraic-geometry-flavoured (label only), fuel 6 | KILL | pump at (6,7); flavour invisible; breakAlg part passes on paper given AEvalnQ design | 2026-12-21 |
| C5 | oracle-separation transplant, fuel 2 | KILL | pump at (2,9); oracle identity invisible to tmCost | 2026-12-21 |
| T1 | fuel 0 tinker (all shapes) | KILL | all costs (0,0), cost_nonconstant fails | 2026-12-21 |
| T5 | behaviour-grade engineered CodeBarrierSlot | KILL as filler | kernel-checked inhabitant exists at Code grade (toy, stipulated oracleCost, no tm_consistent); kept as weakness evidence | 2026-12-21 |
| R1-R3 | form repairs: per-code clock / TM2 grade / clocked subclass | OPEN QUESTION, not a candidate | spectrum-gap question at repaired form; deciding experiment named in candidates.md | 2026-12-21 |

Scoped verdicts (SIM column unchanged from first pass):

| id | SIM (single fuel) | V1 natural clock size+input+1 | V1 engineered clock (toy) | V2 staged | V3 subclass |
|---|---|---|---|---|---|
| C1 (3,2) | KILL pump | PASS-TOY at natural clock (item1_14: gap genuine over ALL codes at clock3 via completeness `mem_codesUpTo_self`+mono; `clock3EvasionBarrier` kernel trio; A4 fails at (3,2)) — was UNKNOWN item1_03 | PASS fields (toy) | PASS-TOY staged (SPEC-CHANGE) | PASS-TOY subclass size<=2 input0 |
| C2 band (4,2..5) | KILL pump + large | FAIL kernel: (4,2) empty at clock 4 | PASS fields (toy, generic flow) | PASS-TOY staged bounded band; unbounded still FAIL bounded | PASS-TOY subclass size<=2 inputs<=1 |
| C3 numeral q* fuel 5 | KILL pump/statability | UNKNOWN (q* unspecified); FAIL if q*=3 (prec pump) | item1_03 | PASS-TOY conditional numeral; self-ref content lost | PASS iff q*<=2; FAIL guard cap q*>=3 size<=2; UNKNOWN intermediate |
| C4 (6,7) | KILL pump | UNKNOWN: clock-6 kernel decide stuck; compiled #eval absent empty | item1_03 | PASS-TOY staged | UNKNOWN named fuel6 subclass spectrum experiment |
| C5 (2,9) | KILL pump | FAIL kernel: unattainable all masks clock 2 | item1_03 | PASS-TOY staged | UNKNOWN leaning FAIL named fuel2 spectrum experiment |
| C6 branch rfind-right | n/a new | FAIL natural: guard exhaustion gives (5,0) oracle; (5,3) empty via prec pump | PASS fields toy clock 7 point (7,3) | PASS-TOY staged fuelB 7 | UNKNOWN kernel all-decide size<=4 input0 fuel7; size<=2 analogue kernel PASS-TOY (5,2) |
| T1 zero clock | KILL | FAIL kernel conditional v1_zero_imp | n/a | FAIL: v2_zero_imp (fuelU=0) | FAIL kernel v3_zero_imp |
| T3 huge q | KILL pump | UNKNOWN (pair blocked, prec active) | n/a | PASS-TOY staged | scoped: PASS-TOY branching q in subclass only |
| T4 exhaustion-only | KILL | FAIL on paper: zero code attains (clock,0) empty | n/a | PASS-TOY staged | FAIL natural subclasses; PASS-TOY crafted singleton only |

Root/coverage attempt (loops item1_06/07):

| step | outcome |
|---|---|
| General schema `lean/CandidateCoverageShadow.lean` | kernel EXIT=0, 0 sorryAx: SchemaSlot/SchemaBarrier (clockU/clockB, predU/predB, ONE Qb, tmU/tmB machine-grounding) |
| Conditional pump | kernel: `schema_pump_imp`, `schema_no_attainable` - Attainable (A4) implies no SchemaBarrier, any instance |
| Derivable regimes | kernel: `attainable_of_input_clock`, `attainable_of_const_clock` (both carry named pump-closure hypotheses) |
| Axiom labels | A1 grounding MODELLING; A2 ONE Qb SPEC; A3 simultaneity SPEC (phase drops it); A4 attainability EXTRA pending item1_07; A5 cheap/bounded/nonconstant SPEC |
| Evasion | item1_07 DONE kernel: `evasionBarrier` (simultaneous, machine-computed, ONE Qb) + `evasion_not_attainable`; coverage theorem FALSE without A4; A4 is EXTRA and independent (evasion is the model). Endpoint: A1+A2+A3+A5+A4 inconsistent; without A4 phase inhabitant exists (toy) |
| A4 in class 1 size clocks | INDEPENDENT (clock=size): `sizeEvasionBarrier` + `sizeEvasion_not_attainable` kernel modulo disclosed native_decide spectrum chunk (`size4_all_ok`, Lean.ofReduceBool); completeness `mem_codesUpTo_self` kernel trio. 2^size/size^2 UNKNOWN (named spectrum experiment) |
| Synthesis item1_12 | Final map in candidates.md "Attainability in real clock classes". Remaining open: 1b spectra, evalB2 projection lemma, TM2 slot structure, completeness for clock-3 natural spectrum, checker constructions. No stall: every named class verdicted or experiment named |
| N1 attainability-Qb natural clock | PARTIAL-KILL boundedViolators (item1_16): universal/breakRel/hf kernel (`qBAtt_universal`, `qBAtt_clock3_notQ`, `qBAtt_one_zero`), bounded FAIL kernel (`qBAtt_not_bounded`: (2,N) unattainable all N). AEvalnQ+`algCostNat_bool` kernel infrastructure for N2 |
| N2 finite-set natural clock | CANDIDATE-COMPLETE (item1_17): `candidateN2` all TM-mirrored fields green, AEvalnQ algCost + AtStar breakAlg witness, kernel trio EXIT=0. Labelling FILLER-UNDER-EXTENDED-SPEC re clock (EXT-G+P-N2*, loop_labelling_watson_03, adopted 2026-12-21 beside RUN 1607; RUN 1607-original STILL-UNDECIDABLE-sharpened: not staging, single fuel not in RUN 1607); no slot-(ii) filler claim under RUN 1607 alone. Checker obligation on paper only (finite table, sister machinery) |
| N3 size-clock evaluator | CANDIDATE-COMPLETE (item1_18): `candidateN3` AEvalnQ algCost, AtStar witness rfind'(pair q q) attains (4,4); native dependency REMOVED item1_20 (`decide +kernel` size4_all_ok, candidateN3 axioms trio only). Labelling FILLER-UNDER-EXTENDED-SPEC re clock (EXT-G+P-N3*, loop_labelling_watson_03; RUN 1607-original STILL-UNDECIDABLE-sharpened). Remaining native chunks in file: size3 oracle F8/F9 only (not in N3 chain) |
| N4 consumed-clock evaluator | CANDIDATE-COMPLETE (item1_18): `candidateN4` evalB2A algCost, AtLoop witness (4,16), kernel trio. Labelling FILLER-UNDER-EXTENDED-SPEC re clock (EXT-G+P-N4* evaluator clause required beyond G* alone, loop_labelling_watson_03; RUN 1607-original STILL-UNDECIDABLE-sharpened) |
| Matrix item1_15 | `papers/candidates_item1/matrix.md`: 16x13 Matrix A + Matrix B (7 parts) + Matrix C (A1-A5). Generic closures: SIM/INPUT/TM2runQ columns. Live region = UNKNOWN 1b/consumed/C3 cells + PENDING-SISTER TM2full/FINCHK + PASS-TOY ceiling cells |
| A4 class 1b (2^size, size^2) | item1_13: spectra COINCIDE on tested points (s=3 full masks F=8,9 native_decide disclosed Lean.ofReduceBool; s=4 F=16 empty native_decide + smart-mask compiled probe). Partial derivation kernel trio: `attainable_sizeClock_small` (pump+pair padding, q' with 2q'+1<=s parity). General attainability UNKNOWN (prec-saturation experiment named). Item1_21: both oracle native tables eliminated kernel-side via pset symbolic route (grep-clean file) |
| A4 in class 2 input clocks | DERIVABLE (endpoint i): `attainable_of_input_clock_witness` + poly2/const corollaries kernel trio; weakened A4' + `schema_pump_imp'` kernel. Hypotheses: sub-clock witness input with admissible pumps (full class predU=True discharges). Degenerate B(x)=x: barrier impossible by guard (A4' vacuous), on paper |
| A4 in class 3 TM2 costs | DERIVABLE (endpoint i) for scoped cost model runQ (steps-to-halt, stepAuxQ queries): `tm2_attainable_breaking` + `tm2_attainable_pos` kernel trio via popChainTM padding (query chain 1 step + pop loop exact steps). Pump lifts to this TM2 cost definition; scoped TM2 slot empty there |
| A4 in class 4 evaluator clocks | INDEPENDENT (endpoint ii): `consumed_not_attainable` kernel trio via evalB2 bound queries<=consumed (empty), loopClock=4, loop_oracle_cost (4,16), costFun_empty_ne. Consumed-clock models sit outside item1_06 schema (evaluator fuel allotment != bits clock) - coverage hole named |

Shadow: `lean/CandidateShadow.lean`, EXIT=0, 0 sorryAx
(`pump_eval`, `pump_tmCost`, `no_tmBarrierSlot`,
`engineeredCodeBarrierSlot`; standard trio axioms only).
Phase shadow: `lean/CandidatePhaseShadow.lean`, EXIT=0, 0 sorryAx
(`evalB_eq_OEvalnQ`, `v1_pump_imp`, `v1_zero_imp`,
`engineeredClockBarrierV1`, spectra clocks 2/3/4/5-prec; clock 6
kernel decide stuck, compiled evidence only, no theorem claimed).
Loop records: `papers/loop_slotii_subgaps_watson_item1_01.md`,
`papers/loop_slotii_subgaps_watson_item1_02.md`,
`papers/loop_slotii_subgaps_watson_item1_03.md` onward.
Full field-by-field tests: `papers/candidates_item1/candidates.md`.
