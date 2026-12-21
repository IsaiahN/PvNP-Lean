# Item 1 combination matrix (SYNTHESIS of loops item1_01-14)

Narrowing summary: 16 rows x 13 columns = 208 cells (Matrix A),
plus Matrix B (7 parts x candidates at SIM) and Matrix C (A1-A5 x
clock classes). Closed by generic theorems (no per-cell test):
SIM pump column for candidates/tinkers (9 cells, `no_tmBarrierSlot`),
INPUT column (16 cells, `attainable_of_input_clock_witness` +
`schema_pump_imp'`), TM2runQ column (16 cells,
`tm2_attainable_breaking` + pump proof shape, loop item1_10).
Per-cell tests remain for: V1nat (spectra per point), SIZE/1b
spectra, CONSUMED candidate spectra, V3 subclass choices.
Live region (cells deciding experiments must touch): column 1b
s=4 full-mask spectra (C1-C6 x 2^SIZE/SIZE2 UNKNOWN cells),
CONSUMED candidate cells C1-C6/T3/T4 (evalB2 consumed spectra),
C3 numeral cells, TM2full column (16 PENDING-SISTER), FINCHK
column (16 PENDING-SISTER), BEHAV column PASS-TOY cells (toy
ceiling only, no filler). Everything else is closed.
Update item1_19: TM2full/FINCHK columns filled from landed sister
loops (tm2slot_01, tm2table_01/fintable_01); 1b columns TOY-ONLY-MAX
per saturation_01 gap (16,4). Live region shrinks to CONSUMED
candidate spectra, C3 numerals, checker instantiation per row.

Vocabulary: KILL-PROVED (kernel theorem cited), KILL-PAPER
(derivation in candidates.md/records), PASS-TOY (kernel toy
inhabitant, labelled; SPEC-CHANGE where V2/V3), FAIL-KERNEL
(computation), UNKNOWN (named experiment), N/A (reason),
PENDING-SISTER. Every cell cites loop + file/theorem.
Cell semantics: row design instantiated in column form with
machine-computed costs (except BEHAV). Synthesis only, except
generic lemmas already kernel-checked in prior loops.

## Matrix A: candidate/toy x form/clock class

Column headers with closure theorems:
- SIM: single global fuel. Closed by `no_tmBarrierSlot`
  (CandidateShadow) for every tm_consistent candidate.
- INPUT: closed by `attainable_of_input_clock_witness` +
  `schema_pump_imp'` (CandidateAttainShadow, item1_09).
- TM2runQ: closed by `tm2_attainable_breaking` (item1_10) +
  pump proof shape (schema_pump_imp' argument on runQ costs).
- SIZE (clock=size): TOY-ONLY-MAX (`sizeEvasionBarrier`).
- 2^SIZE/SIZE^2: TOY-ONLY-MAX per saturation_01 gap (16,4) kernel witness + not-attainable theorems (corrects item1_13 phrase: empty s4 exactly {0,1,2,3,5}, oracle {0,1,2,3,4,5,6,8,9}).
- CONSUMED: TOY-ONLY-MAX (`consumed_not_attainable` gap (4,16)).
- V1nat/V2/V3/BEHAV: per-cell as cited.

| row | SIM | V1nat size+x+1 | V2 staged | V3 subclass | SIZE | 2^SIZE | SIZE^2 | INPUT | CONSUMED | TM2runQ | TM2full | BEHAV | FINCHK |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| C1 (3,2) | KILL-PROVED pump (01, no_tmBarrierSlot) | PASS-TOY gap (3,2) complete (14, clock3_*); upgraded CANDIDATE-COMPLETE N2 evaluator algCost (17, candidateN2); FILLER-UNDER-EXTENDED-SPEC EXT-G+P-N2* (loop_labelling_watson_03; RUN1607-original undecidable) | PASS-TOY staged (04) | PASS-TOY size<=2 (05) | KILL-PAPER pair(q,q) size3 attains (3,2) at fuel3 | KILL-PAPER empty (8,2) in s3 spectrum (13 native all + probe attainment) | KILL-PAPER empty (9,2) s3 (13) | KILL-PROVED generic (09) | UNKNOWN consumed spectrum exp. | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY generic stipulated (01/02 T5 pattern) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| C2 band (4,2..5) | KILL-PROVED pump; unbounded also boundedViolators (01) | FAIL-KERNEL (4,2) empty clock4 (03 spec_clock4) | PASS-TOY staged bounded (04) | PASS-TOY size<=2 (05) | KILL-PAPER (4,2) in size4 empty spectrum (08 probe) | PASS-TOY gap (16,4) in band (saturation_01) | PASS-TOY gap (16,4) (saturation_01) | KILL-PROVED generic (09) | UNKNOWN consumed exp. | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY generic (01) | FAIL-PAPER unbounded false set no finite table (tm2table_01 scope) |
| C3 numeral q* | KILL-PROVED pump + statability (01) | UNKNOWN q* unfixed; FAIL if q*=3 prec (03) | PASS-TOY cond. numeral (04) | PASS iff q*<=2 (05) | UNKNOWN q* (08 exp.) | UNKNOWN (13) | UNKNOWN (13) | KILL-PROVED generic (09) | UNKNOWN (11 exp.) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY generic (01) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| C4 (6,7) | KILL-PROVED pump (01) | UNKNOWN clock6 kernel stuck (03) | PASS-TOY staged (04) | UNKNOWN fuel6 subclass exp. (05) | UNKNOWN size6 spectrum exp. (08) | PASS-TOY transplant to gap (16,4) (saturation_01) | PASS-TOY transplant (16,4) (saturation_01) | KILL-PROVED generic (09) | UNKNOWN (11 exp.) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY generic (01) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| C5 (2,9) | KILL-PROVED pump (01) | FAIL-KERNEL unattainable all masks clock2 (03) | PASS-TOY staged (04) | UNKNOWN leaning FAIL fuel2 exp. (05) | KILL-PAPER (2,9): size2 codes q<=1 any oracle (08 spectra) | UNKNOWN (13) | UNKNOWN (13) | KILL-PROVED generic (09) | UNKNOWN (11 exp.) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY generic (01) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| C6 branch | KILL-PROVED pump (03/10 design at single fuel) | FAIL-KERNEL guard exhaustion + prec (5,3) (03) | PASS-TOY staged fuelB7 (04) | UNKNOWN kernel all-decide size<=4 (05) | UNKNOWN size4 spectrum at (4,q') for q'=4: empty max3, oracle4 = Toy-SZ point (08) — candidate-specific: FAIL by Toy-SZ gap direction (witness differs) | UNKNOWN (13) | UNKNOWN (13) | KILL-PROVED generic (09) | UNKNOWN (11) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY generic (01) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| T1 zero clock | KILL-PROVED cost_nonconstant (01) | FAIL-KERNEL v1_zero_imp (03) | FAIL-KERNEL v2_zero_imp fuelU (04) | FAIL-KERNEL v3_zero_imp (05) | KILL-PAPER clock=size>=1 never 0-fuel (08 def) | KILL-PAPER 2^s>=1 (13) | KILL-PAPER s^2>=1 (13) | KILL-PROVED generic const>=1 witness (09) | KILL-PAPER consumed>=1 pos lemma (11) | KILL-PROVED generic t=0 vacuous (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY generic (01) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| T3 huge q | KILL-PROVED pump all q (01) | UNKNOWN prec-active (03) | PASS-TOY staged pump (04) | PASS-TOY scoped branching q (05) | KILL-PAPER size caps q (08 spectra) | UNKNOWN prec saturation (13) | UNKNOWN (13) | KILL-PROVED generic (09) | UNKNOWN (11) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY generic (01) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| T4 exhaustion | KILL-PROVED pump0 (01) | FAIL-PAPER zero code (clock,0) (03) | PASS-TOY staged (04) | FAIL natural subclasses (05) | KILL-PAPER zero size1 exhaust (08) | KILL-PAPER (13 spectra q=0 attained) | KILL-PAPER (13) | KILL-PROVED generic (09) | UNKNOWN (11) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY generic (01) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| Toy-B behaviour-eng. | KILL-PROVED tm_consistent mismatch (02 T5) | N/A home=BEHAV streak clock not nat (02) | N/A staged mismatch (02) | N/A subclass mismatch (02) | N/A (02) | N/A (02) | N/A (02) | KILL-PROVED generic transplant (09) | N/A consumed mismatch (11) | KILL-PROVED generic transplant (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY kernel inhabitant (02 CandidateShadow) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| Toy-V1 eng-clock | KILL-PROVED single-fuel pump (03) | PASS-TOY singling clock (03) | N/A staged mismatch (04 def) | N/A (05) | N/A clock mismatch (08) | N/A (13) | N/A (13) | KILL-PROVED generic (09) | N/A (11) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY tmCost behaviour (03) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| Toy-V2 staged | KILL-PROVED pump (04 v2_pump_imp fU=fB) | N/A (04) | PASS-TOY home (04) | N/A (04/05) | N/A (08) | N/A (13) | N/A (13) | KILL-PROVED generic (09) | N/A (11) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY (04) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| Toy-V3 subclass | KILL-PROVED quantifier domain (05) | N/A (05) | N/A (05) | PASS-TOY home (05) | N/A (08) | N/A (13) | N/A (13) | KILL-PROVED generic (09) | N/A (11) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY (05) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| Toy-EV schema singling | KILL-PROVED const-clock attainable (07 via 06) | N/A singling≠nat (07) | N/A (07) | N/A (07) | N/A (07/08) | N/A (13) | N/A (13) | KILL-PROVED generic (09) | N/A (11) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY (07) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| Toy-SZ size evasion | KILL-PROVED pump (08) | N/A size≠nat (08) | N/A (08) | N/A (08) | PASS-TOY home (08); CANDIDATE-COMPLETE N3 AEvalnQ algCost (18, candidateN3, native chunk disclosed); FILLER-UNDER-EXTENDED-SPEC EXT-G+P-N3* (loop_labelling_watson_03; RUN1607-original undecidable) | N/A clock mismatch (13) | N/A (13) | KILL-PROVED generic (09) | N/A (11) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY (08) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |
| Toy-CS consumed loop | KILL-PROVED pump (11 via 06) | N/A (11) | N/A (11) | N/A (11) | N/A (11) | N/A (13) | N/A (13) | KILL-PROVED generic (09) | PASS-TOY* home: kernel non-attainable+costs, barrier fields paper (11); CANDIDATE-COMPLETE N4 evalB2A algCost (18, candidateN4); FILLER-UNDER-EXTENDED-SPEC EXT-G+P-N4* evaluator clause (loop_labelling_watson_03; RUN1607-original undecidable) | KILL-PROVED generic (10) | KILL-PROVED tm2slot_01 no_tm2BarrierSlot2/2H (landed) | PASS-TOY* (11) | PASS-TOY sister finite-table checker kernel, agreement hyp. (tm2table_01/fintable_01 landed) |

Notes on N/A toy cells: transplanting a toy whose defining clock
is not the column clock is a form mismatch, recorded N/A rather
than a candidate test; INPUT/TM2runQ generic kills apply to any
transplant by the column theorems where marked KILL-PROVED.

## Matrix B: the 7 slot-(ii) parts x candidate at SIM grade

Parts: P1 universalProof over ALL PPT; P2 Q statable without
slot (i); P3 non-natural/non-relativizing/non-algebrizing;
P4 action currency priced at boundary; P5 fixed cheap f with
not-Q f; P6 non-producing verifier; P7 both currencies unsummed
+ differing closures. Cell = killing part(s) (FAIL) or holds.

| row | P1 | P2 | P3 | P4 | P5 | P6 | P7 | single killer |
|---|---|---|---|---|---|---|---|---|
| C1 | FAIL pump (with breakRel) | holds | holds bounded | holds | holds f=(1,0) | holds verifierCheck indep. | holds pair | P1 x breakRel joint (01) |
| C2 | FAIL pump | holds | FAIL unbounded orig. (Large); band tinker holds | holds | holds | holds | holds | P3 orig.; P1 after tinker (01) |
| C3 | FAIL pump | FAIL statability collapse | holds bounded | holds | holds | holds | holds | P2 then P1 (01) |
| C4 | FAIL pump | holds | holds | holds | holds | holds | holds | P1 x breakRel (01) |
| C5 | FAIL pump | holds | holds | holds | holds | holds | holds | P1 x breakRel (01) |
| C6 | FAIL pump (single-fuel transplant) | holds | holds | holds | holds | holds | holds | P1 (03 design) |
| T1 | FAIL cost_nonconstant companion | holds | holds | holds | holds | holds | holds | cost_nonconstant (01) |
| T3 | FAIL pump all q | holds | holds | holds | holds | holds | holds | P1 (01) |
| T4 | FAIL pump0 | holds | holds | holds | holds | holds | holds | P1 (01) |
| Toy-B | holds at BEHAV | holds | holds | holds | holds | holds | holds | tm_consistent grounding (not a part; 02) |
| Toy-V1 | FAIL quantifier/clock form | holds | holds | holds | holds | holds | holds | single-fuel form (03) |
| Toy-V2 | FAIL staging simultaneity | holds | holds | holds | holds | holds | holds | P1 staging (04, RUN1617) |
| Toy-V3 | FAIL ALL-PPT domain | holds | holds | holds | holds | holds | holds | P1 domain (05) |
| Toy-EV/SZ/CS | FAIL clock form (constancy/instance mismatch) | holds | holds | holds | holds | holds | holds | clock form (07/08/11) |

## Matrix C: schema axioms A1-A5 x clock class

A1 machine-grounding (tmCost/runQ/evalB2 evaluator computes
costs); A2 ONE Qb; A3 simultaneity (clockU=clockB, predU=predB,
ALL domain); A4 attainability; A5 cheap f + bounded + nonconstant.

| axiom | SIM | V1nat | V2 | V3 | SIZE | 2^SIZE | SIZE^2 | INPUT | CONSUMED | TM2runQ | TM2full | BEHAV |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| A1 | HOLDS tmCost | HOLDS | HOLDS tmCost x2 | HOLDS | HOLDS | HOLDS | HOLDS | HOLDS witness-derived | HOLDS evalB2 stated (projection to tmCost not proved, 11) | HOLDS runQ/stepAuxQ | HOLDS tm2slot_01 landed | FAILS stipulated oracleCost (02) |
| A2 | HOLDS | HOLDS | HOLDS one Qb | HOLDS | HOLDS | HOLDS | HOLDS | HOLDS | HOLDS | HOLDS | HOLDS tm2slot_01 landed | HOLDS |
| A3 | HOLDS by def | HOLDS | FAILS staged (04) | FAILS pred domain (05) | HOLDS | HOLDS | HOLDS | HOLDS | HOLDS (11 evasion simultaneous form) | HOLDS scoped (10) | HOLDS tm2slot_01 landed | HOLDS clock-free |
| A4 | DERIVED const (06) | FAILS at clock3 (14), DERIVED? clock>=5 prec (03); per-clock | FAILS by staging separation (04 generic) | FAILS pump-excluded subclasses (05) | INDEPENDENT clock=size (08) | INDEPENDENT general: NOT attainable (saturation_01 (16,4) kernel) | INDEPENDENT (saturation_01) | DERIVED (09) | INDEPENDENT (11) | DERIVED scoped (10) | DERIVED both conventions (tm2slot_01 landed) | FAILS stipulated spectra (02) |
| A5 | per candidate (Matrix B) | per candidate | per candidate | per candidate | HOLDS toys | HOLDS toys | HOLDS toys | HOLDS | HOLDS pos+bound (11) | HOLDS | HOLDS tm2slot_01 landed | HOLDS toy |

Synthesis label: this matrix is synthesis of item1_01-14
verdicts with closure rules applied; no new kernel theorems
were needed (generic lemmas cited were proved in their loops).
Live region = UNKNOWN cells in Matrix A (1b s4 full-mask,
CONSUMED candidate spectra, C3 numerals) + PENDING-SISTER
columns (TM2full, FINCHK) + PASS-TOY cells (toy ceiling, not
filler candidates). Deciding experiments for live cells are
named in their loop records (item1_05, item1_11, item1_13).
