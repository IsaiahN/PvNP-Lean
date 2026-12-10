# Q73 — THE TRANSFER OPERATOR: THE RECURSIVE ALGORITHM OF THE TRANSFORMATION,
# STATED, REPRODUCED BYTE-IDENTICALLY, AND PREDICTING

Written 2026-12-08. Subagent ANALYSIS + COMPUTE pass (Q73 re-execution; the
prior session's compute was lost before banking — the operator script
`scripts/q73_operator.py` survived on disk and was verified and re-run
cleanly end to end). This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md
(the main session stamps). NO LEAN BUILD (the crash guard). NO P=NP OR
P≠NP CLAIM anywhere — the operator is about the TOYS transformation; s = 8
is a CONSTANT; the filters remain filters; the kernel is the arbiter.

Bank list: `scripts/q73_operator.py` -> `q73_operator_out.json` +
`q73_operator_registration.json` (Phase 0, frozen before any compute; the
sequencing rule REPRODUCTION BEFORE PREDICTION enforced in code — the
prediction phase is gated on the reproduction flag). The banked instrument
imported, not reimplemented (`scripts/wf_v3_attempt.py`:
`f_n`/`ftab_for`/`parse_prefix`/`satisfiable`/`evaluate`/`encode`/
`contrastive`/`decodable`); the banked comp-scan/mult_pack transcribed
verbatim from `scripts/q74_ceilingmaker.py` (anchored); the banked census
JSONs consumed verbatim (q61/q62/q71/q71b + q67_depth2_receipts +
q67_band_out_full_census_5to19). Every number below is either a banked field
or a fresh exact computation asserted against one; nothing is minted beyond
the assembly. Log: `Temp\opencode\q73_operator2_20261208_224639.log`
(elapsed 1,293 s).

---

## The header

```
DECIDES:     the carrier transformation stated as an EXPLICIT TRANSITION
             SYSTEM — the state, the step operators, the bridging relation,
             the contrast update — VERIFIED BYTE-IDENTICALLY against the
             banked world (the frozen refuter, all green), the eight lemmas
             derived as the recursion's conservation laws (0 exceptions;
             the resisting layer named WITHOUT a missing state variable),
             the leak-prediction demonstrated POST-reproduction (the three
             τ > ν carriers predicted BYTE-EQUAL from their parents' states
             ALONE + the (P,C) certificates extracted from the PREDICTED
             families scan-free; 174/174 deep cells' parents predicted
             byte-equal), and the perturbation knobs enumerated with four
             variants' loss rates computed — THE TRANSFORMATION DESIGN
             SPACE OPEN FOR BUSINESS: the mint now computes a candidate's
             loss rate BEFORE building. Sub-question (a) answered with a
             TWIST: the pose's kind-chain/slack/fit summary is NOT a
             sufficient state — the demonstration carrier pair (110010 vs
             1101000: same kind chain, same fit status, same continuation
             bits, f = 0 vs 1) names the missing variable, and it is the
             COMPLETED CHILDREN'S 4-BIT TRUTH TABLES on the pending-frame
             stack. The minimal sufficient state is (partial token, stack
             of frames (op, child-count, completed-child table)).
HOURS:       ~3 (the re-execution: the surviving script verified, one
             prediction-side bookkeeping bug fixed — the minimal-multi
             list order — the full pipeline re-run clean; 1,293 s compute).
PRIOR CASE:  Run 932 (the sequencing rule: reproduction BEFORE prediction;
             the four targets loaded); Run 921 (the pure-singleton
             attainment anomaly folded in as a target); Run 914 (the
             attainment sequence as the deepest test — reproduced WITHOUT
             being told the seam exists); Run 927 (the bridge-set
             prediction target: capacity >= 2 AND unbridged); Run 930 (the
             (P,C) certificate recipe, run here on PREDICTED families);
             Run 948 (the two real levers + the four banked identities as
             constraints: ID-1 nu = s1 + H, ID-2 tau_full = s1 + tau_multi,
             ID-3 depth = tau_multi - H, ID-4 the trade-off tier bound —
             all four asserted as invariants at every comp_scan call);
             Run 950 (SIRDIAL: the dial NAMED-ABSENT — reproduced here as
             the drop law's 0-exception determinism); Run 944 caveat C1 +
             watson_unbundled_gaps (the C1 remedy: DECLARE THE COMPLETION
             A TRANSITION SYSTEM — done; the loop is over widths, not
             hypotheses, and it terminated finitely at every width); Q67's
             census data (the 174 deep cells as labeled test data + the
             7,297 band cells); Run 904 (the 8-lemma kit = the invariant
             set); Run 899 (the completion drops); Run 940 (the growth law:
             the kernel IS the operator; THE BRIDGE RULE FIRST in the knob
             ranking); Run 941 (the four design seeds queued).
ANALOGUE:    a formal grammar's derivation as a pushdown automaton: the
             state is the machine configuration (the unread partial token
             + the stack of open frames each HOLDING the truth table of
             everything already parsed beneath it), the step is one input
             bit, and the completion's consumption is the machine's own
             transition relation on mask-flips — the model-checker's
             states-plus-relation form. The banked census is the language
             the machine accepts; this pass wrote the machine down.
LIMIT:       toy scale (widths 1..24 through the banked f; the census
             corpus 6..24); the tau B&B is budgeted (3M nodes — a
             budget-skipped cell is REPORTED, never guessed; 0 skips
             fired on the corpus); the kit census runs 6..18 (the banked
             residual's own window); the variant loss rates are computed
             at widths 6..14 only (the simulator's first window; the
             scaled widths are the queue's next leg); the four Run 941
             design seeds + the bridge rule are QUEUED for the simulator
             (this pass enumerated the knobs and computed four variant
             loss rates; the seeds' simulated loss rates are the next
             pass's compute); no P=NP or P≠NP claim anywhere — the
             filters remain filters.
```

---

## §1 THE OPERATOR, STATED (the pose's object, with the C1 remedy folded in)

**THE TRANSITION SYSTEM.** The completion-as-process remedy (Run 944 C1) is
not a redesign bolted on — it IS the operator's form:

- **THE STATE** (sub-question (a) answered): a descent state
  `(partial, stack)` — the unread partial token (a proper prefix of one of
  the prefix-free tokens `00`=F, `010`=x0, `011`=x1, `10`=not, `110`=and,
  `111`=or) and a stack of pending frames `(op, child-count, tab)` where
  `tab` is the COMPLETED CHILD'S 4-BIT TRUTH TABLE. The pose's contrast
  summary (|I|, the structure counts, the slack profile U1/U2/exact-fit) is
  DERIVED from this state — and the state-equivalence anchor PROVES the
  derivation cannot be inverted: the suspended prefixes `110010` (and-frame,
  child1 = x0, table 12) and `1101000` (and-frame, child1 = not F, table 15)
  carry the SAME kind chain, the same slack/fit status and the SAME
  continuation bits, yet complete differently under the identical
  continuation `10010`: **f = 0 vs f = 1**. The truth tables on the stack
  are a state variable the pose's summary does not carry. That is the
  sub-question (a) finding, stated as a demonstration, not an assertion.
- **THE STEP OPERATORS** — one move class, made explicit: **append one
  bit**. The step advances the descent one token step: it either COMPLETES
  (the tree finishes; `('C', table)`) or stays SUSPENDED (`('S', state)`).
  The grammar's named moves are the SAME step function applied at different
  parent classes: a pad (an accepted parent's child) and a completion (a
  suspended parent's child that finishes) are one operator. The machine is
  anchored against the banked parse: 4,094 strings at widths 1..11 —
  decodability, completion length L, SAT, and f all agree, 0 mismatches.
- **THE BRIDGING RELATION** (the process-modeling upgrade, Run 944 C1's
  named form): the completion's consumption stated as a RELATION over
  states, not a state map. For a child `z·b` at width m+1 and every mask M,
  writing M = M'·e (a parent mask M' plus the last-bit choice e):

  > f_child(z·b flipped at M) = f_parent(z flipped at M') if the parent-flip
  > descent COMPLETES within m bits; otherwise the CONTINUATION outcome of
  > the suspended descent state fed the bit (b⊕e): COMPLETE-UNSAT or
  > still-suspended ⇒ the child flip is REALIZED (f = 0); COMPLETE-SAT ⇒
  > RESCUED (the contrast unit is consumed).

  This relation is the bridge anatomy's derivation-side form: a completion
  "bridges" exactly when the continuation outcome is COMPLETE-SAT, and the
  Run 927 bridge-set conditions (capacity >= 2 AND unbridged) are read
  directly off the predicted realized-mask family.
- **THE CONTRAST UPDATE** (the recursion's conservation layer): per move,
  what |I| and the structure counts become —

  > **contrast never enters at old positions**: I_child ∩ parent-positions
  > = I_parent (the enter-law; 0 violations at EVERY completion child at
  > EVERY width 6..24), and **the drop law**: drop = |rescues| − [last bit
  > contrastive] (0 violations at every completion child, every width).

  The operator is the full transition relation (the pose's fallback: "the
  full transition relation, if the max loses information the leaks need" —
  it does; the relation is what predicts).

**THE FOUR BANKED IDENTITIES AS CONSTRAINTS** (Run 948), asserted as
invariants at every profile computation: ID-1 `nu = s1 + H` (exact by
construction of the comp-scan), ID-2 `tau_full = s1 + tau_multi` (the split
law; the B&B anchored against the banked ascending scan at six carriers),
ID-3 `depth = tau_multi − H` (the singleton layer CANCELS — verified in the
depth law's component form below), ID-4 the trade-off tier constraint
`nu ≤ s1 + (n−s1)/2` (asserted at every comp-scan call; never violated).

---

## §2 THE BYTE-IDENTICAL REPRODUCTION (the frozen refuter: ALL GREEN)

The sequencing rule enforced in code: Part D (the prediction) is gated on
the reproduction flag and ran only after every assert below passed. The
corpus, listed:

1. **The state-equivalence anchor**: 4,094 strings, widths 1..11 — the
   operator's descent vs the banked `parse_prefix`: decodability, L, SAT, f
   — **0 mismatches**.
2. **The transcription anchors**: walls16 `1011100111010011`, lift17
   `10111001110100110`, k18att `101110111011100010`, k19att
   `1111111111000000000` — realized / n_minimal / nu / s1 / H all
   **BYTE-EQUAL**; tau anchored at six carriers (the four + C16/A17/B17),
   B&B == banked ascending scan == banked value.
3. **The population** (the recursion generates the accepted SET from the
   rules alone, `A_n = PAD(A_{n-1}) ∪ COMPLETE(S_{n-1})`): **BYTE-IDENTICAL
   at all 24 widths** against q61 (1..17), q62 (18/19), q71 (20..22),
   q71b (23/24); set-equality vs the banked ftab's accepted set verified at
   12/16/19; the n=16 trichotomy 33,609 / 21,868 / 10,059 **BYTE-EQUAL**.
4. **The |I| census** (19 widths, 6..24): every histogram **BYTE-IDENTICAL**;
   the cap `maxI ≤ n−2` HOLDS at every width (margins c ∈ {2,3,4});
   the identity `maxUB = n − ceil(c/2)` at 19/19.
5. **Run 899's completion drops**: byte-identical at 18 and 19 (counts,
   n0/n1, parent/child |I| extremes, drop mean/min/max); the drop law and
   the enter-law hold with **0 violations at every completion child at
   every width 6..24**.
6. **Run 905's zero-leak boundary**: 0 leaks at every width 6..24; the
   depth≤2 pad-completion enumeration of the 10,059-prefix suspended class:
   40,236 events, 3,092 accepted completions, **0 beat the cap**, and the
   max landing |I| (15) EQUALS maxI(18) — the enumeration lands exactly AT
   the census cap.
7. **The reject currency**: the suspended class's |I| reaches n−1 at
   16..20 (the un-capped side the cap protects) — reproduced.
8. **The k ladder** (6..24, the sound UB-descending early stop over the
   recursion's own populations): k = 3, 5, 7, 8, 7, 9, 10, 11, 12, 12, 14,
   14, 15, 16, 17, 19, 19, 20, 21 — **BYTE-IDENTICAL**; **THE ATTAINMENT
   SEQUENCE TIGHT = {7, 8, 9, 11, 13, 21} REPRODUCED FROM THE RULES ALONE**
   (Run 914's deepest test: the intermittent sequence falls out of the
   operator, without being told the seam exists).
9. **The pure-singleton anomaly** (Run 921): reproduced and EXTENDED —
   every banked attainer's (s1, nu, H, n_minimal) byte-matched at 20..24;
   the anomaly holds: 23's ceiling is pure-singleton (the |I|-max carrier
   `10111011101110011100010`, nu 20 = s1 20 + H 0), 20/21/22 and 24's
   attainers carry H ≥ 1; the operator's full attainer census extends the
   bank: at 23 the k-tier hosts SIX nu=20 attainers, of which exactly ONE
   is pure-singleton — **the width-dependent attainment is a property of
   the top tier's carrier KIND, derived not sampled**; the 23-maker's two
   pads are rescue-free (rescues 0, the drop law verified) and
   pure-singleton-ness SURVIVES them.
10. **The 174 deep cells** (the labeled test data): 174/174
    **BYTE-IDENTICAL** — tau, nu, s1, H, the minimal multi families, the
    depth 2 — through the banked f.
11. **The 7,297 band cells** (the tau>ν positions, widths 13..19):
    7,297/7,297 byte-identical (nu, tau, s1, H; the tau B&B budget-skipped
    on 0 cells — reported, never guessed); **THE DEPTH LAW** in its exact
    component form — banked depth = Σ over the conflict-graph components of
    (tau_i − nu_i) — **0 violations**; the named cells' depth capacities
    (the max sub-family gap, exact enumeration) byte-match q64:
    C16 = 1, A17 = 2, B17 = 2, walls = 0, and the completed residues'
    depths 1/1/1/0 = capacity − units-bridged, exactly the Run 927 law.
12. **The coverage law** (Run 904's kit, the fresh mechanism census against
    the banked residual): the residual BYTE-EQUAL as a SET at every width
    6..18 (1,837 carriers; the banked 9:8, 11:19, 13:44, 14:68, 15:102,
    16:320, 17:304, 18:972); the kit's detectors fired 3,485,913 times.

**VERDICT: the operator reproduces the banked world EXACTLY. Zero refuters.**

---

## §3 THE EIGHT LEMMAS AS THE RECURSION'S CONSERVATION LAWS (sub-question (b))

Each kit lemma is a REWRITE of the operator: a one-bit edit under which the
descent re-completes (at the same or a shorter length) into a SATISFIABLE
tree — the flip is a CLOSED WALK of the step function (edit → the descent
diverges → re-completes SAT). All eight, fresh at widths 6..18, **0
exceptions**:

| lemma | conservation (the move, stated) | fires |
|---|---|---|
| U1_trailing | the tail: the parse stops at L; any bit p ≥ L is not read — the descent's own termination | 3,126,570 |
| U2s_var_exchange | the single-var rename: the leaf's 3rd bit re-reads as the twin var; SAT invariant under the full renaming | 204,688 |
| U3_root_not_trunc | the root re-entry: the not's child re-reads F; early completion at 4 | 31,227 |
| U4_root_var_trunc | the root re-entry: the not's var child re-reads its middle bit to F | 32,764 |
| U6_root_kind_swap | the root kind re-entry: the and/or head's bit 0 re-reads as a var leaf of the same length | 43,830 |
| U8_F_var_coalesce | the coalescence: the F leaf + one following bit re-reads as a var leaf (needs a pad bit) | 32,764 |
| U5chain_swap | the not-chain phase move: the 10/10/00 boundary re-phases into 111/010/00 | 2,181 |
| U10_and_root_2nd_bit | the and-root re-entry: bit 1 re-reads the root as not + a State atom | 11,889 |

**THE KIT IS EXPLAINED: all eight fall out as the recursion's conservation
laws.** The resisting layer is NAMED and it is NOT a missing state variable:
the 426,457 shift-carried instances (length-changing truncations /
same-length recompositions) are the recursion's DERIVED-but-not-
uniformly-lemma'd moves — compositions of the step function's own
diverge-and-recomplete walks, measured, not axiomatized. The state answer
(sub-question (a)) is the completed children's truth tables; nothing else
is missing.

---

## §4 THE LEAK-PREDICTION (post-reproduction, per the sequencing rule; sub-question (c))

**The gate**: all twelve reproduction asserts green → the prediction ran.

**D.1 — the three τ > ν carriers, from the parents' states ALONE** (the
child's ftab NEVER read): the operator's step function, run forward from
each parent (all three are pad-children of ACCEPTED parents, rescue-free),
predicts each child's realized-mask family **BYTE-EQUAL** and each
(tau, nu, depth) byte-equal — and each prediction says
**this-move-sequence-under-consumes BEFORE the census sees it**:

| cell | parent (class) | predicted family | predicted (τ, ν, depth) | banked | (P,C) certificate from the PREDICTED family | f-calls |
|---|---|---|---|---|---|---|
| C16 `1111110100000000` | `111111010000000` (accepted) | BYTE-EQUAL | (9, 8, 1) | (9, 8, 1) | C = {11-13, 11-12, 10-12-13} point-free triple; HOLDS | 7 |
| A17 `11110101000000101` | `1111010100000010` (accepted) | BYTE-EQUAL | (10, 9, 1) | (10, 9, 1) | C = {11-13, 9-13, 9-11}; HOLDS | 8 |
| B17 `11111101010000100` | `1111110101000010` (accepted) | BYTE-EQUAL | (10, 9, 1) | (10, 9, 1) | C = {7-9, 5-9, 5-7}; HOLDS | 6 |

The Run 930 (P,C) certificate recipe runs ON THE PREDICTED FAMILIES: each
cell's certificate verifies scan-free (6–8 f-calls) — the leak's witness is
computable from the operator's prediction without any census.

**D.2 — at scale**: all **174/174** deep cells' parents predicted
BYTE-EQUAL (the family, the singletons, tau, nu, and the depth 2) from the
parent's state alone [179 s].

**D.3 — the bridge-set conditions** (Run 927's exact target), tested on the
predicted structure: the 174 deep cells all bank depth 2 = capacity ≥ 2
with ZERO bridging (no minimal mask meets both units); the 7,123 depth-1
cells bank capacity 1 or capacity-2-with-a-bridge; the three named cells
bank 1 = 1−0 (C16) and 1 = 2−1 (A17/B17). **Q64 converts from anatomy to
derivation.**

**Run 950's verdict, reproduced operator-side**: the consumption is
DETERMINISTIC — the drop law and the enter-law are exact per-completion
identities with 0 exceptions at every completion child at every width: the
consumption is a FUNCTION OF THE STATE, not a threshold on the population.
The dial is named-absent BECAUSE the realization relation is deterministic
given the descent state; there is nothing for a probabilistic dial to sit
on.

---

## §5 THE PERTURBATION KNOBS (sub-question (d): the mint's simulator)

**The knobs enumerated** (the free parameters of the recursion):

- `knob-token-leaves` — the leaf encodings: the F width, the var count
  (the coalescence and the exchange knobs).
- `knob-alternation` — which op-chains are legal (the not-under-not
  lock-step).
- `knob-truncation` — the tail acceptance (the U1 domain: exact fit vs
  trailing).
- `knob-token-order` — **NONE**: the token set is prefix-free, so the
  descent has no order choice (a FINDING, not a knob).
- `knob-sat` — the 2-var quantifier (the demand side's keying; not
  perturbed — the supply-side knobs are the mint's).

**The K0 anchor**: the parameterized descent reproduces the banked |I|
histograms at 6..14 byte-exactly (0 mismatches) — the simulator is the
banked grammar, parameterized.

**The variant loss rates, COMPUTED FROM THE RULES before any build**
(accepted counts and the cap margin n − maxI, widths 6..14):

| variant | knob perturbed | accepted 6→14 | margins (n − maxI) | verdict |
|---|---|---|---|---|
| **V0-base** | — (the anchor) | 24, 50, 105, 224, 468, 962, 1957, 3988, 8124 | 3, 2, 2, 2, 3, 3, 3, 3, 4 | the banked grammar |
| **V1-no-not-under-not** | alternation | 24, 48, 100, 212, 444, 910, 1828, 3680, 7444 | 3, 4, 2, 2, 3, 3, 4, 3, 3 | cap HOLDS; population loss 8.4% at 14 — a mild, cap-safe variant |
| **V2-F-3bits** | token-leaves (F width) | 22, 46, 92, 199, 398, 842, 1684, 3451, 6902 | 2, 2, 3, 2, 3, 2, 3, 3, 4 | cap HOLDS; population loss 15.0% at 14 |
| **V3-exact-fit-only** | truncation | 0, 2, 5, 14, 20, 26, 33, 74, 148 | —, 1, 1, **0**, 1, **0**, 1, **0**, **0** | **THE CAP BREAKS** (maxI = n at 9/11/13/14) and the population collapses to the completion class (98.2% loss at 14) — the truncation knob is CAP-BEARING |
| **V4-single-var** | token-leaves (var count) | 14, 29, 61, 129, 268, 545, 1107, 2245, 4558 | 2, 1, **0**, 1, 2, 3, 1, **0**, 1 | **THE CAP BREAKS** (maxI = n at 8 and 13); population loss 43.9% at 14 |

**THE SIMULATOR'S FIRST LAW, read off the variants**: the banked grammar's
cap margin sequence (2,3,4 — the c(n) ∈ {2,3,4} of the census) is NOT an
accident of the carrier set; it is ENFORCED by specific rules. Two of the
four knobs (truncation, var count) BREAK the cap maxI ≤ n−2 when perturbed
— the coalescence/exchange structure is load-bearing for Run 905's
zero-leak law — while the alternation and F-width knobs keep the cap and
only move the population curve. The design space is OPEN FOR BUSINESS: a
candidate transformation's loss rate (population + cap margin + the
completion drops) is now a SIMULATION READOUT, computed before building.

**The transformation design space's queue** (Run 941's four design seeds +
the bridge rule, ranked by Run 940's measured ledger — THE BRIDGE RULE
FIRST), each evaluable in the simulator before any build:

1. **THE BRIDGE RULE** (Run 940's knob #1, measured: 2,484 of the 2,519
   cap2-consumed depth-1 cells at n=19 are bridge-consumed) — the
   completion-side intervention on the bridging relation itself; Run 948's
   lever (b), the graph's ONLY clean, unconfounded do-edge into depth
   (ID-3 makes the tier a non-confounder).
2. **List-decoding's emit-candidates move** (Guruswami–Rudra): the
   completion emits candidate structures instead of FORCING a resolution —
   perturbs exactly the forced-resolution step of the bridging relation.
3. **The zig-zag decoupling algebra** (Reingold–Vadhan–Wigderson): a new
   COMPOSITION OPERATOR on the grammar's parts whose algebra decouples
   capacity from bridging — the crossing rewritten as a product operation.
4. **Slepian–Wolf's split-with-joint-settlement**: two operations — one
   carries capacity, one carries depth — with joint settlement; the
   trade-off becomes a rate region, not a wall.
5. **CSS's nested two-structure composition**: a capacity-carrier and a
   depth-carrier, nested (the C2 ⊆ C1 condition) — the nesting constraint
   is checkable IN the operator's state.

The simulator's instrument is this pass's Part D machinery (the
parent-state-forward prediction) + Part E's parameterized descent; the
seeds' simulated loss rates are the queue's next leg, scored by Pose C.

---

## §6 WHAT THIS ARMS

- **Q64**: converts from anatomy to derivation — the three cells' leaks
  are now DERIVED from the operator (the parents alone), and the bridge-set
  conditions are read off predicted families.
- **Q71**: the constructed scaled cells' design inherits the operator's
  attainer-kind derivation (the pure-singleton anomaly is a top-tier
  carrier-kind property; the 23-maker's rescue-free pads are the template).
- **Q72**: the design space has its simulator — five seeds queued, the
  bridge rule first, loss rates computable before building.
- **The lower bound over the transformation class**: the record stops
  SAMPLING the transformation and starts COMPUTING it.

**The standing rule holds**: no P=NP or P≠NP claim anywhere; the filters
remain filters; the kernel is the arbiter; the circle turns.
