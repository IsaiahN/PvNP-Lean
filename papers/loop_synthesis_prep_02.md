# Loop synthesis_prep_02: synthesis addendum 3 preparation, branch-ready draft (records only, no verdict)

DECIDES: the exact conditional placeholder fills for
{{SQUARED_THEOREM}}, {{PRODUCT_THEOREM}} and {{MINSET}} in all four
branches PP, PS, SP, SS; the P2 full-test protocol as an executable
checklist with measured HEAD baselines; and grep-able landing triggers
that flip each placeholder from conditional to asserted.
HOURS: one prep pass over landed records and HEAD grep baselines; no
build run (sister rooms running), no Lean edit.
PRIOR CASE: papers/final_verdict_synthesis.md PRE-DRAFTED APPENDIX
P0-P3 (loop_synthesis_prep_01, branch table and P2 checklist draft);
papers/loop_pathmap_01.md Tree C leaves A1, A2, A4, A6a, A6b;
papers/loop_doppler_retro_01.md A1/A2 gauges (Part 2);
papers/clock_grouping_coverage.md minimum-set analysis;
REMAINING_TASKS.md A4/A6 (outside repo, lines 243-253).
ANALOGUE: n/a (prep of a synthesis appendix; world sources enter only
through records already landed).
LIMIT: A1 and A2 are OPEN at HEAD (verified below). No branch below is
asserted. Bound-form saturation never fills a placeholder. Every fill
for unlanded A1/A2 results stays conditional. No P=NP or P!=NP claim;
no circuit lower bound.

## WATSON framing

QUESTION: can addendum 3 be filled mechanically the moment A1 and A2
land, using only fill text drafted now from banked conditional forms,
a P2 checklist with measured baselines, and grep-able triggers?

DOMAIN CENSUS (actors, before any branch is chosen):
- Synthesis appendix: actor papers/final_verdict_synthesis.md sections
  P0-P3 at HEAD; currency: placeholder terms; anchor: HEAD d13ed57a.
- Squared room (A1): actor lean/SquaredBoundShadow.lean; currency:
  kernel receipts; status at finish check: persistence UNKNOWN both
  clocks (loop_sqbound_31, f88cc3bb, VERDICT lines 125-126).
- Product room (A2): actor lean/BothCollapseShadow.lean; currency:
  kernel receipts; status at finish check: general forall-codes bound
  NOT proved, minimum stays 7 (loop_collapse_32, d06cafdd, lines
  101-114). collapse_33 is in flight in the working tree and NOT
  landed (finish check: no papers/loop_collapse_33.md tracked, HEAD
  still d13ed57a).
- Protocol set: actors SlotIIAtom plus the five shadows named in P2
  step 1; currency: EXIT codes and grep counts; anchor: HEAD grep
  baselines measured this pass.
- Path map: actor papers/loop_pathmap_01.md Tree C; currency: named
  leaves A1a-A1m, A2a-A2n, A4, A6a, A6b.

TETHER (primary, verbatim):
- Fig 6 :32 "An instrument is not built from a description. It is
  improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget
  are different facts, and they issue different instructions.
  Underivable: go outside. Unreachable-at-budget: the term is already
  in the closure and was not found, so the remedy is more search, not
  another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make
  the sought-for shape an ORDINARY TERM. Write down what an answer
  would look like, bind it, and let it accrue a residual like anything
  else. Then the preference is refusable by the same test as
  everything else."
Triangulation: Fig 5 :65-66 with Fig 6 :32 and Fig 8 :40-42.
TRIANGULATED. Use, per line: Fig 6 :32 classifies this prep as
improving the returning appendix instrument (prep_01), not building a
verdict from description. Fig 8 :40-42 separates A1/A2 (both
unreachable-at-budget: named solver and budget terms owed) from the
proved impossibilities elsewhere in the synthesis. Fig 5 :65-66
licenses binding each fill, baseline and trigger below as an ordinary
named term with a grep test, refusable at integration by the same
test.
WORLD: none opened this pass.

## 1. Head check at finish (A1/A2 openness verified)

- HEAD at finish check: d13ed57a (papers loop_tc0_gen_03), unchanged
  from prep start. No sqbound_32 or collapse_33 record is tracked at
  HEAD (`git ls-files papers/loop_collapse_33.md
  papers/loop_sqbound_32.md` returns nothing); both rooms are
  in flight in the working tree (lean/SquaredBoundShadow.lean and
  lean/BothCollapseShadow.lean modified at prep start) and are used
  as fact nowhere below.
- A1 OPEN: loop_sqbound_31 VERDICT (f88cc3bb): unconditional general
  Phi_pair OPEN (line 110), general cg OPEN (lines 113-114), general
  H(prec) OPEN (line 117), persistence UNKNOWN both clocks (lines
  125-126), DERIVED-ABOVE-B0 not earned (line 126).
- A2 OPEN: loop_collapse_32 VERDICT (d06cafdd): general Phi^sharp(K)
  < altQ forall d>=d0 NOT proved (lines 101-103); exact remaining
  term (i) Env5sharp2_prec_le_EnvPrec3 with sharp2-own budgets,
  blocked at snd=0 prevsum (lines 103-112); minimum stays 7 (line
  114). Finish check: `git grep -c "Env5sharp2_prec_le_EnvPrec3" HEAD
  -- lean/BothCollapseShadow.lean` returns no line (0 hits at HEAD).
- Doppler gauges carried, not re-measured (loop_doppler_retro_01
  Part 2): A1 dominant term consistent phi, rate 0 over 3 loops
  since isolation at sq29, ETA unbounded at false-side-prescription
  zoom. A2 dominant term Env5sharp2_prec_le_EnvPrec3 budget source,
  ETA interval [12, unbounded], recent-window rate preferred.
  Tree C leaf mapping (loop_pathmap_01 section 4.1/4.2/4.4): A1a-A1h
  open FORMALIZATION, A1i-A1l DISCHARGED conditional/fragment forms,
  A2a-A2e open FORMALIZATION, A2f/A2k/A2l/A2m/A2n DISCHARGED, A4 and
  A6a/A6b ENGINEERING gated by A1+A2.

## 2. Branch table update: exact conditional fills

Branch naming follows prep_01 exactly: PP = squared GAP-PERSISTS and
product GAP-PERSISTS; PS = squared GAP-PERSISTS and product
SATURATES; SP = squared SATURATES-BY-DEPTH and product
GAP-PERSISTS; SS = squared SATURATES-BY-DEPTH and product SATURATES.
SATURATES always means actual saturation above an explicit bound
stated in the landed theorem (PRE-DRAFTED APPENDIX P0). Bound-form
crossing is neither outcome in any branch.

### 2.1 Fill F-SQ-COND (conditional squared fill, banked today)

Exact text to substitute for {{SQUARED_THEOREM}} while A1 is open
(conditional form only, usable in PP and PS as the hypothetical
GAP-PERSISTS fill; it asserts no persistence):

> pair_hit_fresh_of_prescribed (lean/SquaredBoundShadow.lean,
> loop_sqbound_31, f88cc3bb): Phi_pair(a,m) <= (B+2)^(2^(D+1))
> WHENEVER a consistent phi <= B(a,m,code) exists matching both
> zeroEq systems on the false-side essentials, D = max coordDepth+1
> (pair_hit_fresh_or_nil adds the []-essential disjunct t'=t0, bound
> via given hit, disclosed). Unconditional cases banked without the
> phi hypothesis: pure true-head Phi=m
> (hitBound2_of_depB2_truehead, loop_sqbound_29) and pure false-head
> Phi1(m) transfer (hitBound2_of_falseHead_ess_transfer,
> loop_sqbound_29); cf4 Phi=(sqrt(sqrt m)+1)^4
> (hitBound2_cf4_via_ess, loop_sqbound_30, replayed f88cc3bb);
> disjoint none (rfind'_succ_pair_disjoint_none, loop_sqbound_30).
> General consistent-phi existence in (a,m,code): OPEN
> (loop_sqbound_31 D4). Conditional only; no unconditional squared
> persistence asserted.

### 2.2 Fill F-SQ-SAT (hypothetical squared saturation fill, SP/SS)

Exact text to substitute for {{SQUARED_THEOREM}} only after a landing
matching trigger T-SQ-SAT in section 4 passes P2 (nothing banked
today fills this):

> CONDITIONAL on a landed DERIVED-ABOVE-B0 squared theorem: above
> the explicit bound B0 stated in that theorem, empty spectra attain
> the oracle gadget values at every depth, for clockSq1 and clockSq0
> at the scopes stated in the theorem (per-clock scope recorded
> explicitly, PRE-DRAFTED APPENDIX P0). No unconditional-claimed
> Phi_pair and no bound-form crossing fills this placeholder.

### 2.3 Fill F-PROD-COND (conditional product fill, banked today)

Exact text to substitute for {{PRODUCT_THEOREM}} while A2 is open
(conditional form only, usable in PP and SP as the hypothetical
GAP-PERSISTS fill; it asserts no persistence):

> EnvPrec3 guarded prec uniformity banked (loop_collapse_32,
> d06cafdd): EnvPrec3_le_EnvPrec, Psi-v5_prec_le_EnvPrec3 (HEAD
> lean/BothCollapseShadow.lean line 22939, name with capital Psi) and
> Psi-v5_prec_le_closed <= (m+1)*2^m*(Bf F + Bg F) (line 23002);
> Psi-v5_precSatCode_lt_altQ3 forall s>=2 (d0=2, line 23018);
> stopSumB_le numeric bound (line 23139). Sharp2 composition
> Env5sharp2_prec_le_EnvPrec3 with Env5sharp2-own fuel-indexed
> budgets (snd=0 prevsum repair): NOT LANDED at finish check (0 hits
> at HEAD; no loop_collapse_33.md tracked). General forall-codes
> Phi^sharp(K) < altQ at K=3d+4: OPEN. The Env5-tower majorant
> crossing is bound-form only, not saturation (loop_collapse_32
> lines 96-103). Conditional only; no unconditional product
> persistence asserted.

(Note on names: the file spells the Psi-v5 family with the capital
Psi glyph, e.g. Ψv5_prec_le_EnvPrec3 at line 22939. The ASCII
transliteration Psi-v5_prec_le_EnvPrec3 above is the record's
spelling in loop_collapse_32; the closer greps the file spelling.)

### 2.4 Fill F-PROD-SAT (hypothetical product saturation fill, PS/SS)

Exact text to substitute for {{PRODUCT_THEOREM}} only after a landing
matching trigger T-PROD-SAT in section 4 passes P2 (nothing banked
today fills this; loop_collapse_32 lines 96-100 record no saturation
family found, actuals GAP-side on all tested families):

> CONDITIONAL on a landed actual product saturation theorem: above
> the explicit bound stated in that theorem, empty spectra coincide
> with oracle spectra for prodClock=s*(x+1) (kernel attainments at
> or above altQ, infinitely often, at the scopes stated). Cap
> attainments of the v2 envelope (loop_collapse_19) are bound-form
> saturation only and do not fill this placeholder.

### 2.5 Fill F-MINSET (both branching outcomes)

Guard quoted from papers/clock_grouping_coverage.md (minimum-set
analysis): "product both (s*(x+1)) - not a function of the sum, so
not covered by 4; minimum set needs it separately unless a
both-generic richness characterization (richness_01 RichPad,
refuted for natural/size/2^size; satisfaction open for product-type)
closes the both class wholesale" (lines 83-87), and "If they do,
minimum = 6 mechanisms; if product-type clocks differ from sum-type
on attainability, minimum = 7 as listed" (lines 97-99). Restated as
the P1 guard in PRE-DRAFTED APPENDIX (lines 913-919): slots 4 and 5
collapse into one both-class only when both landed theorems are
stated at both-class grade, checked by protocol step 5 before
{{MINSET}} is filled with 6.

Exact texts to substitute for {{MINSET}}:

- F-MIN6 (PP and SS only, and only if both landings pass the
  both-class-grade check in P2 step 5):
  "6 slots: constant, input-generic, code-separation, both-class,
  consumed, TM2-steps"
- F-MIN7 (PS and SP always; PP and SS as well if either landing is
  per-clock only or fails the both-class check):
  "7 slots: constant, input-generic, code-separation, linear-both,
  product-both, consumed, TM2-steps"

So MINSET = 6 iff product collapses into the sum-type both-class at
attainability level, which under the prep_01 table requires the
same-outcome branch (PP or SS) at both-class grade; in every other
case MINSET = 7 with product named as separator (loop_collapse_02,
6c11c742; loop_collapse_03, 3392a828, as cited in prep_01).

### 2.6 The four branch paragraphs with fills substituted

Each paragraph below is the exact draft final paragraph for its
branch IF the named triggers land and P2 passes in full. Until then
every paragraph stays conditional in form (the prep_01 discipline).

- PP (squared yes, product yes; F-SQ-COND upgraded by trigger
  T-SQ-GAP, F-PROD-COND upgraded by trigger T-PROD-GAP, F-MIN6):
  "Final verdict, conditional on the squared and product persistence
  theorems named in section 4 passing protocol P2 in full: the
  squared clocks GAP-PERSISTS at both clocks (sq1 and sq0, per-clock
  scopes as landed) and the product clock GAP-PERSISTS (actual gaps
  at arbitrarily large K, K=3d+4 form); slots 4 and 5 collapse into
  one both-class and the minimum covering set is 6 slots:
  constant, input-generic, code-separation, both-class, consumed,
  TM2-steps. Today the banked forms F-SQ-COND and F-PROD-COND are
  conditional only and this paragraph is NOT asserted."
- PS (squared yes, product no; F-SQ-COND upgraded by T-SQ-GAP,
  F-PROD-SAT, F-MIN7):
  "Final verdict, conditional on the squared persistence theorem and
  the actual product saturation theorem named in section 4 passing
  protocol P2 in full: the squared clocks GAP-PERSISTS (F-SQ-COND
  upgraded form) while the product clock SATURATES above the bound
  in F-PROD-SAT; the product clock is the separator between slots 4
  and 5 and the minimum covering set is 7 slots: constant,
  input-generic, code-separation, linear-both, product-both,
  consumed, TM2-steps. Today no product saturation theorem exists
  and this paragraph is NOT asserted."
- SP (squared no, product yes; F-SQ-SAT, F-PROD-COND upgraded by
  T-PROD-GAP, F-MIN7):
  "Final verdict, conditional on the squared saturation theorem and
  the product persistence theorem named in section 4 passing
  protocol P2 in full: the squared clocks SATURATE-BY-DEPTH above
  the bound in F-SQ-SAT while the product clock GAP-PERSISTS
  (F-PROD-COND upgraded form); the product clock is the separator
  between slots 4 and 5 and the minimum covering set is 7 slots:
  constant, input-generic, code-separation, linear-both,
  product-both, consumed, TM2-steps. Today no squared saturation
  theorem exists and this paragraph is NOT asserted."
- SS (squared no, product no; F-SQ-SAT, F-PROD-SAT, F-MIN6 only at
  both-class grade, else F-MIN7):
  "Final verdict, conditional on the squared and product saturation
  theorems named in section 4 passing protocol P2 in full: the
  squared clocks SATURATE-BY-DEPTH above the bound in F-SQ-SAT and
  the product clock SATURATES above the bound in F-PROD-SAT; slots
  4 and 5 collapse into one both-class and the minimum covering set
  is 6 slots: constant, input-generic, code-separation, both-class,
  consumed, TM2-steps (7 if either theorem lands per-clock only).
  Today neither saturation theorem exists and this paragraph is NOT
  asserted."

Branch-independent closing sentences are unchanged from prep_01
PRE-DRAFTED APPENDIX P1 (B1 trichotomy, B0 on-image form, STOC
user-supplied-verbatim status, sq1K64_table residue) and are not
re-drafted here.

## 3. P2 readiness: serialized order and grep baselines at HEAD

### 3.1 Exact serialized build order (SlotIIAtom first)

Run from lean/, one invocation at a time, pass-alone, no parallel
lake (memory-contention lesson, loop_clockfreephi_02 through _06;
prep_01 P2 step 1). Stop at the first nonzero EXIT and record where.

1. `lake build SlotIIAtom` (main module, EXIT=0 required).
2. `lake env lean SquaredBoundShadow.lean`
3. `lake env lean BothCollapseShadow.lean`
4. `lake env lean ClockFreePhiShadow.lean`
5. `lake env lean BridgeCodingShadow.lean`
6. `lake env lean BridgeTransferShadow.lean`
7. Any further file named by a landed theorem, in dependency order,
   one at a time, EXIT recorded per file.

No build was run in this pass (sisters running); the order above is
the prep_01 P2 order instantiated with the per-file command form the
banked loop records use for shadows (serialized `lake env lean
<file>`, e.g. loop_sqbound_31 line 129, loop_collapse_32 line 116).

### 3.2 Grep inventory checklist with measured HEAD baselines

All baselines below measured at HEAD d13ed57a with `git grep`
against HEAD (working-tree sister edits excluded by construction).
Files: lean/SlotIIAtom.lean lean/SquaredBoundShadow.lean
lean/BothCollapseShadow.lean lean/ClockFreePhiShadow.lean
lean/BridgeCodingShadow.lean lean/BridgeTransferShadow.lean.

| # | Command (run at repo root) | Baseline at HEAD d13ed57a | Pass rule at integration |
| --- | --- | --- | --- |
| G1 | `git grep -c "sorryAx" HEAD -- <6 files>` | SlotIIAtom:2 (comment lines 15 and 8692 only); other five files: 0 lines | 0 sorryAx in any axiom print (G5); source diff vs baseline recorded |
| G2 | `git grep -c -w sorry HEAD -- <6 files>` | no output (0 in all six; grep exit 1) | must stay 0 |
| G3 | `git grep -c -w admit HEAD -- <6 files>` | no output (0 in all six; grep exit 1) | must stay 0 |
| G4 | `git grep -c "native_decide" HEAD -- <6 files>` | SquaredBoundShadow:1; BothCollapseShadow:17; SlotIIAtom, ClockFreePhiShadow, BridgeCodingShadow, BridgeTransferShadow: 0 | diff vs itemized baseline (3.3); any new site fails until adjudicated |
| G5 | `git grep -c "#print axioms" HEAD -- <6 files>` | SlotIIAtom:180; SquaredBoundShadow:216; BothCollapseShadow:252; ClockFreePhiShadow:90; BridgeCodingShadow:217; BridgeTransferShadow:47 | print axioms for the two landing theorems plus deps; standard trio only |
| G6 | `git grep -n "Lean.ofReduceBool" HEAD -- lean/SquaredBoundShadow.lean lean/BothCollapseShadow.lean lean/SlotIIAtom.lean` | 3 doc lines (SquaredBoundShadow:196; BothCollapseShadow:32,1366); 0 in SlotIIAtom | Lean.ofReduceBool in a landing theorem's axiom print fails that branch |

Discrepancy with prep_01 P2 step 3, recorded: prep_01 expected
"exactly 1 in SquaredBoundShadow at sq1K64_table; 0 in every other
built file". The HEAD baseline refutes the second clause for
BothCollapseShadow (17 token lines, 12 tactic sites itemized in
3.3). The corrected pass rule is diff-against-baseline plus the G5/G6
axiom-dependency check (a persistence theorem depending on any
native site fails), not a blanket zero outside SquaredBoundShadow.
Closer action: replace prep_01 P2 step 3 expectation with this
section's baseline table at integration; do not edit the banked
prep_01 record.

### 3.3 Native itemization (sq1K64_table and BothCollapseShadow)

- SquaredBoundShadow: exactly 1 token line. Theorem sq1K64_table at
  line 1318, `native_decide` tactic at line 1321. Downstream kernel
  uses sq1K64_empty_ne (line 1323), sq1K64_oracle (line 2689, kernel
  by decide per line 2701), sq1K64_gap (line 2703). Axiom prints for
  sq1K64_table and sq1K64_gap at lines 7869-7870.
- BothCollapseShadow: 17 token lines = 12 tactic sites + 5 doc
  mentions. Tactic sites by preceding theorem (HEAD line numbers):
  prodK16_oracle (629), prodK24_oracle (641), prodK36_oracle (653),
  tower1_empty (1390), tower2_empty (1394), tower3_empty (1398),
  tower4_empty (1402), tower16_empty (1407),
  phi_counterexample_eval (1417), gated_empty (2319),
  EBonce_not_sound (15625 `:= by native_decide`, 15627 bare tactic).
  Doc mentions only: lines 30, 15219, 15614, 16612, 17004.
  `git grep -c` counts token lines, so the G4 baseline 17 is lines,
  and the tactic-site count is 12. The closer recounts both ways:
  `git grep -c "native_decide" HEAD -- lean/BothCollapseShadow.lean`
  (expect 17 at baseline) and the itemized list above.
- `Lean.ofReduceBool` source mentions (G6): SquaredBoundShadow
  line 196 (header disclosure), BothCollapseShadow lines 32 and
  1366. No other built file mentions it at HEAD.

### 3.4 Axiom-print protocol (executable form)

For each landing theorem T in {squared theorem, product theorem}
and every new theorem they depend on, run the print the records
already use, appended in a scratch check or read from the file's
own `#print axioms T` line if present:

`#print axioms <T>`

Pass iff the printed set is a subset of {propext, Classical.choice,
Quot.sound} (project-standard trio; early SlotIIAtom grades
no-axioms/propext-only per synthesis section 1) and contains neither
sorryAx nor Lean.ofReduceBool. Baseline print-line counts per file
are G5 above; the sq1K64_table print (line 7869) is the one named
Lean.ofReduceBool source and neither persistence theorem may depend
on it (prep_01 P2 step 4, unchanged).

### 3.5 Remaining P2 steps (unchanged from prep_01, baselined here)

Step 5 statement-scope check (actual not bound-form; clocks
quantified; both-class grade before F-MIN6) and step 6 placeholder
sweep (`git grep -c "{{" papers/final_verdict_synthesis.md`, expect
the prep_01 placeholder definitions only, 0 after filling) and
step 7 docs sweep are carried verbatim from prep_01 P2. Baseline
for step 6 at HEAD: placeholders {{SQUARED_THEOREM}},
{{PRODUCT_THEOREM}}, {{MINSET}} occur in PRE-DRAFTED APPENDIX P1
(lines 910-911 and the four branch paragraphs).

## 4. Landing triggers (grep-able patterns, mechanical flip)

Each trigger is a conjunction: (a) a NEW theorem name in the landing
file matching the pattern at a commit after d13ed57a, (b) the P2
protocol of section 3 passing in full for that file, (c) the
statement-scope read in P2 step 5 confirming actual (not bound-form)
content at the stated clocks. (a) alone never flips a placeholder.

- T-SQ-GAP (flips {{SQUARED_THEOREM}} from F-SQ-COND to asserted
  GAP-PERSISTS in PP/PS): new theorem in lean/SquaredBoundShadow.lean
  matching `theorem [A-Za-z0-9_']*(Phi_pair|EmptyPhi|pair_hit|hitBound2_pair)[A-Za-z0-9_']*`
  whose statement has NO consistent-phi hypothesis (no phi/B premise)
  and concludes a simultaneous hit below the gadget for all k>=k0,
  for clockSq1 and clockSq0 (one theorem per clock also triggers, per
  clock, scope recorded). Grep at integration:
  `git grep -n -E "theorem .*(Phi_pair|EmptyPhi)" HEAD -- lean/SquaredBoundShadow.lean`
  Baseline at d13ed57a: the only Phi_pair forms are the conditional
  `pair_hit_fresh_of_prescribed` (line 12462) and
  `pair_hit_fresh_or_nil` (line 12519), both with phi hypotheses;
  neither matches the no-hypothesis condition. Alternative A1h
  trigger (pathmap leaf A1h): a new kernel no-solution pair theorem
  matching `theorem .*(no_common|no_solution|no_hit)[A-Za-z0-9_']*`
  for a straight pair with mixed short essential coordinates; this
  closes A1 on the preservation side and the closer records the
  outcome form it actually proves, not GAP-PERSISTS by default.
- T-SQ-SAT (flips {{SQUARED_THEOREM}} to F-SQ-SAT in SP/SS): new
  theorem matching `theorem [A-Za-z0-9_']*(sq[A-Za-z0-9_']*saturat|saturat[A-Za-z0-9_']*sq|DERIVED_ABOVE_B0[A-Za-z0-9_']*|gadget_attain[A-Za-z0-9_']*)`
  with an explicit B0 and actual empty-spectrum attainments at or
  above gadget values beyond B0. Grep:
  `git grep -n -i "saturat" HEAD -- lean/SquaredBoundShadow.lean`
  then the scope read. Baseline: no squared saturation theorem;
  existing `*_gap` names (cf4_sq1_gap line 6751, cf4_sq0_gap line
  6818, sq1K64_gap line 2703) are finite/family gaps, none triggers.
- T-PROD-GAP (flips {{PRODUCT_THEOREM}} from F-PROD-COND to asserted
  GAP-PERSISTS in PP/SP): first the exact named term from
  loop_collapse_32 REMAINING, `Env5sharp2_prec_le_EnvPrec3` (baseline
  0 hits at HEAD, section 1), i.e.
  `git grep -n "Env5sharp2_prec_le_EnvPrec3" HEAD -- lean/BothCollapseShadow.lean`
  must return a theorem (not a comment); then a composed closed-form
  theorem matching `theorem [A-Za-z0-9_']*(Env5sharp2[A-Za-z0-9_']*altQ|sharp[A-Za-z0-9_']*lt_altQ|Phi[A-Za-z0-9_']*sharp[A-Za-z0-9_']*)`
  concluding Phi^sharp(K) < altQ forall d>=d0 at K=3d+4 (or the
  landed equivalent general form). Both halves required: the
  composition lemma alone is not persistence.
- T-PROD-SAT (flips {{PRODUCT_THEOREM}} to F-PROD-SAT in PS/SS): new
  theorem matching `theorem [A-Za-z0-9_']*(saturat[A-Za-z0-9_']*altQ|altQ[A-Za-z0-9_']*saturat|prod[A-Za-z0-9_']*attain[A-Za-z0-9_']*)`
  with actual tmCost attainments at or above altQ infinitely often,
  above an explicit bound. Grep:
  `git grep -n -i "saturat" HEAD -- lean/BothCollapseShadow.lean`
  Baseline exclusions (bound-form, never trigger):
  Psi-v3_precSatCode_saturation (line 16505, bound-form on a failed
  trajectory family), the v2-cap attainments of loop_collapse_19,
  and EnvPrec3/Env5 majorant crossings. The closer checks the
  statement proves actual tmCost attainments, not cap values.

When a trigger fires, the closer fills exactly one branch paragraph
(section 2.6), sets {{MINSET}} per section 2.5 after the P2 step 5
both-class read, supersedes the appendix by the integration
addendum, and records the landing commit beside each filled name.
No other placeholder text changes.

## 5. Doppler fields (Tree C, synthesis-prep leaf only)

Per loop_doppler_retro_01 field definitions (N_before/N_after named
open terms, net shift, zoom depth, error_named), scoped to the
synthesis-prep leaf only (pathmap Tree C leaves A1a-A1h, A2a-A2e
unchanged and open):

- Synthesis-prep leaf: N_before 3 (branch fills asserted-conditional
  form missing, P2 baselines unmeasured, landing triggers unnamed)
  -> N_after 0 for the prep leaf (F-SQ-COND/F-PROD-COND fills drafted
  from banked forms, G1-G6 baselines measured at HEAD, T-* triggers
  named). Net shift +3 closures on the prep leaf. Zoom depth:
  appendix/protocol stratum (no new mathematical stratum). Rate:
  prep leaf closed in 1 loop by construction (records draft).
  error_named yes (missing term named exactly:
  Env5sharp2_prec_le_EnvPrec3, 0 hits at HEAD; consistent phi with
  B in (a,m,code), OPEN at loop_sqbound_31 D4).
- Tree C overall: unchanged by this prep. A1 ETA unbounded at
  current zoom, A2 ETA [12, unbounded] recent-window preferred
  (loop_doppler_retro_01 Part 2, carried not re-measured). A4, A6a
  (fill execution) and A6b (protocol execution) remain open and
  gated by A1+A2 (REMAINING_TASKS A4/A6 lines 243-253). Closing the
  prep leaf moves no gating distance; it removes drafting risk at
  integration, which is the Fig 5 ordinary-term point and nothing
  more.

## VERDICT

Prep complete, no verdict claimed. Branch fills drafted: F-SQ-COND
(banked sqbound_31 conditional Phi_pair tower(B) plus unconditional
pure-head m/Phi1(m), cf4 and disjoint cases, loop/commit refs in
2.1), F-SQ-SAT, F-PROD-COND (banked collapse_32 EnvPrec3 +
precSatCode d0=2 + stopSumB state and sharp2 composition status at
finish check, 2.3), F-PROD-SAT, F-MIN6/F-MIN7 with the
clock_grouping_coverage both-classes guard quoted (2.5), and the
four branch paragraphs PP/PS/SP/SS with fills substituted (2.6).
P2 readiness: serialized build order SlotIIAtom first (3.1), grep
checklist G1-G6 with HEAD d13ed57a baseline counts and commands
(3.2), native itemization including sq1K64_table and the 12
BothCollapseShadow tactic sites (3.3; prep_01 P2 step 3 expectation
corrected by measurement), axiom-print protocol (3.4). Landing
triggers T-SQ-GAP, T-SQ-SAT, T-PROD-GAP, T-PROD-SAT as grep-able
name patterns with baselines (section 4). Closed by this prep: the
synthesis-prep leaf only (section 5 Doppler fields). A1 and A2
remain OPEN at HEAD d13ed57a (verified section 1); every placeholder
for unlanded A1/A2 stays conditional. No P=NP or P!=NP claim; no
circuit lower bound.
