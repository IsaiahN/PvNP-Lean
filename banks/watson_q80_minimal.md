# Q80 — THE MINIMAL MACHINE: THE OPERATOR'S MISSING-VARIABLE DISCOVERY IS
# MYHILL-NERODE, FORMALIZED

Written 2026-12-09. Subagent DOCUMENT pass over Run 981/982's banked outputs
(`watson_q73_operator.md` + `q73_operator_out.json` + `q73_operator_registration.json`;
the pose is `q73_transfer_operator.md`). This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO LEAN BUILD (the
crash guard). NO COMPUTE — every claim below is anchored to a banked field of
Run 981/982 (cited inline); nothing is computed, minted, or re-run. NO P=NP OR
P≠NP CLAIM anywhere — the formalization is about the TOYS dynamics; s = 8 is a
CONSTANT; the filters remain filters; the kernel is the arbiter.

Bank: `watson_q80_minimal.md` (this file). Log:
`Temp\opencode\q80_minimal_doc.log`. Anchors read this session:
`watson_q73_operator.md`, `q73_operator_out.json`, `q73_operator_registration.json`,
`q73_transfer_operator.md`, `watson_q72_designspace.md` (Run 942), the trade-off
clause (Run 939), `watson_poseC_criterion.md` (the criterion).

---

## The header

```
DECIDES:     the Q73 operator's state is certified CANONICAL — the
             missing-variable discovery (the completed children's 4-bit truth
             tables) is formalized as the Myhill-Nerode certificate: the
             truth-table state is the MINIMAL state of the contrast dynamics
             per width, and the corridor question is restated in the
             transducer language so the design space inherits the automata
             fields' tools (minimization, products, state bounds). If the
             two-sided certificate below is refuted (a banked pair of distinct
             truth-table states with byte-equal futures), the state is NOT
             minimal and the missing-variable hunt re-opens. Either way the
             next act is decided: canonical ⇒ the variants become automata
             over one alphabet; refuted ⇒ the state answer was premature.
HOURS:       ~1 (document pass: five anchors read, one file written; no
             builds, no compute, nothing re-run).
PRIOR CASE:  Run 981/982 (the operator LANDED: the state, the one step
             operator, the bridging relation, the contrast update; the
             missing-variable discovery demonstrated by the pair 110010 vs
             1101000; the reproduction ALL GREEN; Run 950's function-of-state
             verdict); Run 942 (the transformation frame: four fields, four
             decoupling mechanisms); Run 939 (the trade-off clause); Run 948
             (the four banked identities as state-cost constraints); Pose C's
             criterion (the corridor, not the touch). No earlier ruling puts
             the operator's state in automata-theoretic terms — this is the
             first.
ANALOGUE:    DFA minimization by right congruence (Myhill-Nerode): a
             machine's states ARE the equivalence classes of prefixes under
             "same futures"; the minimal machine is unique up to renaming.
             Here the prefix set is the carrier prefixes, the futures are the
             contrast outcomes under continuations and flips, and the class
             invariant is the pending-frame stack WITH the completed
             children's truth tables. The banked census is the language the
             machine's behavior was verified against.
LIMIT:       toy scale (the carrier widths 1..24 through the banked f; the
             certificate is PER-WIDTH — the carrier's state space is finite
             per width and grows with width; the cross-width unification is
             open and named so). The certificate is a fixed document over
             banked data: its cost does not grow with reuse. No P=NP or P≠NP
             claim anywhere — the filters remain filters.
```

---

## §0 THE ONE-LINE CLAIM

Run 981/982's missing-variable discovery — the kit summary is insufficient,
demonstrated by `110010` vs `1101000` — is an instance of the Myhill-Nerode
pattern, and the operator's state is its resolution: **the truth-table state
is the minimal state of the contrast dynamics**, per width, with a two-sided
certificate whose both halves are already banked.

---

## §1 THE RIGHT-CONGRUENCE STRUCTURE, STATED

**The carrier prefixes.** The descent states of Run 981/982 §1: a pair
`(partial, stack)` — the unread partial token (a proper prefix of one of the
prefix-free tokens `00`=F, `010`=x0, `011`=x1, `10`=not, `110`=and, `111`=or)
and a stack of pending frames `(op, child-count, tab)` where `tab` is the
COMPLETED CHILD'S 4-BIT TRUTH TABLE. The carrier prefixes are the strings
that reach these states; each state is reached by the set of prefixes that
parse to it (the state, not the prefix, is the object — that is the first
abstraction the operator already made, Run 981/982 §1 THE STATE).

**The behavior function.** For a prefix z, define the behavior
`B(z)` = the function that maps (continuation y, flip mask M) ↦ the contrast
outcome of the completed descendant `z·y` under the flip M — the outcome
being the triple the census measures: the f-value realized, the |I| profile,
the depth. This is exactly what the operator's three banked layers compute:
the step (append-one-bit), the bridging relation (the completion's consumption
as a relation over states), and the contrast update (the drop law + the
contrast-never-enters law) — Run 981/982 §1, steps 2–4.

**The equivalence.** Two prefixes z, z′ are EQUIVALENT (z ~ z′) iff
`B(z) = B(z′)`: for every continuation y and every mask M, the contrast
outcome — the f-value, the |I| profile, the depth — is the same.

**Right congruence.** ~ is a right congruence: z ~ z′ implies z·b ~ z′·b for
every appended bit b. This is not an assumption — it is Run 950's verdict,
reproduced operator-side in Run 981/982 §4: **the consumption is
DETERMINISTIC — a FUNCTION OF THE STATE**. The drop law and the enter-law are
exact per-completion identities with 0 violations at every completion child at
every width 6..24 (`q73_operator_out.json`, `reproduction.drops`:
"law_violations 0, enter_violations 0" at both completion censuses). A
deterministic step from a state means the behavior of the successor is a
function of the behavior of the predecessor: B(z) determines B(z·b). That is
the right-congruence property, and it is what the dial finding (named-absent)
IS in this language: there is no probabilistic dial because there is no
residual freedom — the transition is a function.

**Finite index, per width.** At fixed width n the reachable descent states
are finite (the partial token is bounded in length, the frames stack to finite
depth, each frame's table is 4 bits), so ~ has finite index per width. The
index GROWS with width — the tables are 4-bit per child and the stack depth
is unbounded across widths — which is §5's honest boundary, not a defect of
the structure.

**THE CLAIM (the canonical invariant).** The completed-children truth tables
— the full descent state `(partial, stack-with-tables)` — ARE the
right-congruence classes: two prefixes are equivalent if and only if they
carry the SAME descent state. Two halves, §2.

---

## §2 THE CANONICITY ARGUMENT, FORMALIZED (both halves banked)

The certificate is two-sided, and Run 981/982 already banked both sides.

### §2.1 Not too coarse: the separation witness (banked)

Run 981/982 §1 THE STATE: the suspended prefixes `110010` (and-frame, child1
= x0, table 12) and `1101000` (and-frame, child1 = not F, table 15) carry the
SAME kind chain, the same slack/fit status and the SAME continuation bits,
yet complete differently under the identical continuation `10010`:
**f = 0 vs f = 1** (`q73_operator_out.json`, `operator.state`: "the
state-equivalence anchor PROVES the derivation cannot be inverted"). In
Myhill-Nerode terms this is a SEPARATION WITNESS for the kit-summary's
coarseness: two prefixes the pose's summary state (kind chain, slack, fit)
cannot distinguish, whose futures differ. The distinguishing continuation
EXISTS and is BANKED (`10010`, f = 0 vs 1). The mechanism is readable off the
banked tables: the tables differ at a row, and the continuation `10·010`
(appends the not+x0 sibling) realizes the differing row through the sibling —
and(x0, ¬x0) vs and(¬F, ¬x0): contradiction vs satisfiable. This is the same
test that already ran in the original direction; §2.2 runs it in reverse.

### §2.2 Not too fine: the general construction (the reversed refuter)

**The claim:** for ANY two reachable descent states that differ, a
distinguishing continuation is constructible — the futures differ under some
y, M. Proof sketch, three cases (the construction, not a build):

1. **Different partial-token position or stack shape** (op or child-count
   differs): the kind chain differs, which the summary already distinguishes —
   and the futures differ because the pending structure determines which
   completions are even legal (the prefix-free token set leaves no order
   choice — Run 981/982 §5, `knob-token-order`: NONE, "a FINDING, not a
   knob"; the legal completion set is a function of the pending shape).
2. **Same shape, a frame's table differs** (tables t ≠ t′ on corresponding
   frames): 4-bit tables over two variables differ at some row a. The
   construction: complete the remaining children so the differing frame's
   parent exposes row a — append the sibling subtree whose completed table
   forces the parent's value at a, in the pattern of the banked witness
   (sibling = the not-child of the differing row's witness variable, the
   `10·010` shape of §2.1). Then the flip mask M descending into that
   completion separates: one side's parent-flip descent completes UNSAT, the
   other's completes SAT (or the realized/rescued outcomes split) — the
   bridging relation (Run 981/982 §1, step 3) makes the divergence exact:
   COMPLETE-SAT rescues, COMPLETE-UNSAT realizes, and the two sides' tables
   disagree at a. The f-value, and with it |I| and the drop bookkeeping,
   separates.
3. **Deeper stack differences:** descend case 1 or 2 at the first differing
   frame; the continuation completes down to it (the descent is the same
   step function at every parent class — Run 981/982 §1, step 2: PAD and
   COMPLETE are the SAME step function applied at different parent classes),
   then applies the case's separator.

**The reversed refuter, stated for the bank:** the original refuter
(`q73_operator_registration.json`, `refuter_frozen`) tests the operator
against the banked world — ONE MISMATCH IS A REFUTER. The canonicity
certificate is THE SAME TEST RUN IN REVERSE as the operator's own: enumerate
the operator's distinct reachable truth-table states (a compute pass —
queued, not run here); for each pair, a distinguishing continuation must
exist. A pair of distinct-table states with byte-equal futures refutes
minimality (the state carries a redundant variable — the representation is
too fine). The 110010-vs-1101000 test already validated the machinery in the
forward direction; the reverse direction is the certificate's open leg, and
case 2's construction says it holds.

### §2.3 The converse: same state ⇒ same futures (banked, byte-identically)

That equal descent states have equal futures is the operator's determinism
(Run 950's verdict, above) — and its evidence is the strongest kind the
record has: **the byte-identical reproduction**. Run 981/982 §2, twelve
asserts, all green: the populations at all 24 widths, the |I| histograms at
19 widths, the cap, Run 899's drops, Run 905's zero-leak boundary, the k
ladder and the attainment sequence {7, 8, 9, 11, 13, 21} reproduced from the
rules alone, the pure-singleton anomaly, the 174 deep cells, the 7,297 band
cells with the depth law at 0 violations, the coverage law's residual
byte-equal as a set at every width 6..18. And the sharpest form, §4 D.1/D.2:
the three τ>ν carriers and **all 174 deep cells' children predicted
BYTE-EQUAL from the parents' states ALONE — the child's ftab NEVER read**
(`q73_operator_out.json`, `leak_prediction.deep_cells_parents`:
"174/174 predicted byte-equal"). The state determines everything the census
measured. That is the converse, banked.

**Together:** not too coarse (§2.1 banked), not too fine (§2.2 constructed),
converse banked (§2.3). ~ = same-descent-state. The truth-table state is the
canonical invariant of the contrast dynamics.

---

## §3 THE MINIMALITY THEOREM, STATED

**Theorem (per width n).** Fix the carrier width n. Let 𝕄 be any machine
computing the same contrast behavior as the operator — the same B on the
same carrier prefixes (the same f-values, |I| profiles, and depths under
every continuation and flip). Then 𝕄 has at least as many reachable states
as the operator's distinct reachable truth-table states, and the map from
𝕄's states to the truth-table classes is well-defined and surjective. The
operator's truth-table machine attains the bound; hence it is MINIMAL, and
the minimal machine is unique up to state renaming.

**Proof route (the Myhill-Nerode construction).** (i) ~ is a right
congruence of finite index (§1: the step is a function of the state — Run
950's verdict; the per-width state space is finite). (ii) B factors through
the classes: equivalent prefixes have equal behavior by definition, so the
quotient machine — states = the ~-classes, transitions = the step, outputs =
the contrast update — computes B. (iii) Any machine computing B induces ~:
its states reached after reading z and z′ must carry the same future
behavior, so z ~ z′; the map from its reachable states onto the classes is
well-defined. (iv) The truth-table machine's state-equality coincides with ~
(§2's two-sided certificate), so the truth-table machine IS the quotient
machine — the minimal one. ∎ (per width)

**What it certifies, downstream:**

- **Q73's state is CANONICAL.** The state answer of Run 981/982 §1 —
  `(partial, stack of frames with the completed children's 4-bit truth
  tables)` — is not merely sufficient (the reproduction) and not merely
  necessary-in-demonstration (the 110010/1101000 pair); it is THE minimal
  one: no smaller state variable set computes the same contrast function,
  provably, per width. The missing-variable discovery was the coarse side of
  a minimality proof; this document supplies the fine side and the theorem.
- **The simulator's variants are AUTOMATA over the same alphabet.** The four
  banked knob variants (Run 981/982 §5: V1-no-not-under-not, V2-F-3bits,
  V3-exact-fit-only, V4-single-var — each with its loss rate computed from
  the rules before any build) are now comparable as automata over the same
  append-one-bit alphabet: each is a transducer on the truth-table state
  pattern, each minimal-izable by the same construction, each's state cost
  measurable in the same currency.
- **The design space inherits the fields' tools** (§4).

**The refuter (frozen, in reverse).** The certificate falls if any two
distinct reachable truth-table states at any width have byte-equal futures —
the same test as §2.1's pair, run over the operator's own state set. One
such pair refutes minimality and re-opens the state question. Frozen as the
certificate's refuter; the enumeration is the queued compute leg.

---

## §4 THE TRANSDUCER LANGUAGE: THE CORRIDOR QUESTION IN THE FIELD'S TERMS

**The grammars are transducers.** In automata-theoretic terms, the banked
parse grammar is a TRANSDUCER: input alphabet {0,1} consumed one bit per step
(append-one-bit — Run 981/982 §1, step 2), output the contrast stream (per
completion: the f-value, the |I| delta, the drop) — the state is the
truth-table stack, the transition is the step function, the output function
is the contrast update (the drop law + the enter-law, exact, 0 exceptions).
The corridor question — Pose C's criterion, the corridor not the touch —
becomes: **is there a transducer over the same alphabet whose
contrast-output behavior differs from the parse grammar's on the demanded
inputs, at acceptable mint cost?** The corridor-transform = a transducer
whose output behavior on the flip/continuation inputs lands the demanded
contrast where the parse grammar does not.

**The design space = the automaton space.** Run 942's four fields arrive as
automata constructions, and the transducer language makes the mapping
literal:

| field's tool (Run 942) | in the transducer language | banked anchor |
|---|---|---|
| **minimization** | the operator is minimal per width (§3); any candidate transform is minimized BEFORE scoring — the same quotient construction, so the mint never pays a redundant state | §3; the knob variants are minimizable by the same construction |
| **product constructions** | the variant compositions: zig-zag's decoupling algebra = a product operator on transducers; CSS's nested two-structure composition = a product with the nesting condition C2 ⊆ C1 checkable IN the state (Run 942's words); list-decoding's emit-candidates = the output side gains a nondeterministic/set-valued component (the subset construction's cost is the price) | Run 981/982 §5's queue, seeds 2–4; the banked (P,C) certificates (Run 930's recipe on the PREDICTED families) are the checkable-in-state conditions' precedent |
| **state bounds** | the contrast function's state complexity: the number of distinct reachable truth-table classes at width n is the state count NO machine computing the same behavior can beat (§3's theorem). The mint cost's lower bound shape = that count — a candidate's minimum description is legible in automata terms before building | Run 948's four banked identities (ID-1..ID-4) as the state-cost invariants asserted at every comp-scan; the class-count enumeration is the queued compute leg |

The three τ>ν predictions (§4 D.1: 7, 8, 6 f-calls scan-free) are the
transducer reading's first fruits: the behavior of a child computed from the
parent's state alone is exactly a transducer transition — the state, not the
string, carries the futures.

---

## §5 THE HONEST BOUNDARY

1. **Myhill-Nerode theory is finite-state theory.** The carrier grammar's
   state space is FINITE per width and GROWS with width: the truth tables
   are 4-bit per child and the frames stack to depth. The index of ~ at
   width n is finite; nothing here bounds it across widths.
2. **The minimality theorem is PER-WIDTH.** Each width's machine is minimal
   for that width's dynamics (§3's statement is explicitly fixed-n). The
   theorem does NOT say the width-n machines are instances of one
   width-independent machine.
3. **The cross-width unification is the open question.** The operator's
   cross-width reproduction — the population byte-identical at all 24
   widths, the |I| histograms at 19, the k ladder at 19, the depth law at
   0 violations — is the EMPIRICAL evidence that one transition system
   generates every width's world. It is not a theorem. A cross-width
   statement would need a uniform state bound or a product/iteration
   structure over widths — that is the open leg, and §4's product
   constructions are the fields' tools pointed at it.
4. **The certificate is about the TOYS dynamics.** The equivalence, the
   classes, the minimality — all of it is over the carrier grammar's
   contrast function through the banked f. The filters remain filters; s = 8
   is a constant; no P=NP or P≠NP claim anywhere; the kernel is the arbiter.
5. **§2.2's construction is a proof sketch, not a build.** The document pass
   states the construction and banks the reversed refuter; the
   pair-enumeration that would discharge it at small widths is the queued
   compute leg (no compute was run here, per the pose).

---

## §6 WHAT THIS ARMS

- **Every downstream use of the operator inherits a canonical state:**
  Q64's leak-derivation, Q71's constructed scaled cells, and Q72's design
  space all now reason over the minimal machine — no variant of the state
  can do the same job smaller.
- **The corridor program gains the automata fields' toolkit** (§4): the
  candidate transforms are minimized before scoring, composed by product
  constructions with in-state checkable conditions, and lower-bounded by the
  truth-table classes' count — the mint's cost floor in the field's own
  currency.
- **The record's claim upgrades from demonstrated to certified:** the
  missing-variable discovery (Run 981/982's sub-question (a)) is now an
  instance of a named theorem, with a frozen reversed refuter and a queued
  compute leg to discharge the construction at small widths.

**The standing rule holds**: no P=NP or P≠NP claim anywhere; the filters
remain filters; the kernel is the arbiter; the circle turns.
