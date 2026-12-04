# B6 / S3 - THE PRICING OF THE GENERAL-CIRCUIT RUNG - the paper-form
## pricing the S2 -> S3 step: the s-size De Morgan DAG class, the bridge's honest target, the rung where the complexity content actually lives

**Provenance:** `bridge_circuit_substrate_paper_form.md` (the substrate ladder's S3
definition: the s-size general circuit over {AND2, OR2, NOT}, unrestricted fan-out, the
De Morgan DAG class, census-shaped receipts only; S4/TC0 named and deprioritized; and the
barrier assessment: at S3 the deliverable is a witness-set statement for a FIXED language,
never a function-property) is the discipline this document prices under. `Block5f.lean`
(BR3-d, BANKED, zero sorries) is the S2 invariant-side's step machinery the pricing builds
on: the transfer engine `evalRich_congr_head`, the errs-set `errsSetAC0` with both
membership directions, the condition-F biconditional `defPairF3_iff` (closing exactly as
far as the S0 form), the placement hypothesis-forms (`TailHeadLockedS2` /
`RestHeadLockedS2` / `PairHeadLockedS2`, never theorems, the escape kernel-checked as data:
`escapeGate` reads wire 7 > 6 = two_k_deep), the step `certInvAC0_extend` conditional on
exactly the selection load `hF`, and the `SelAC0` packaging + both conditional closures
(`trackInvAC0_all_conditional` / `trackInvAC0_all_from_one_conditional`). The S2 side now
mirrors the S0 shape (Block5c's `certInvC_extend`, Block5d's `SelC`, Block5e's Route B
scaffold); this document prices what the MIRROR does and does not buy at the next rung.
`BridgeAc0R.lean` + `BridgeAc0.lean` supply the S1/S2 encodings, the measures, and the exact
flattening (`flattenRich_length_le`: `s * 2^w`). `record/data/s2_sweep_results.json`
supplies the S2 census data (6 runs at n = 6/8, s = 1..3, ALL WITNESS, flatten-shadow 0
mismatches, the realized escape: at n = 8, tip `10101000`, k_deep = 3, two_k_deep = 6,
`P_gate_deepest_wire_read = 7 > 6`, `gates_reading_past_tip = 1`).
**FILTERS-LEVEL PLAN ONLY. There is NO P = NP claim and NO P != NP claim of any kind here or
downstream; every schema, route, class and price below is a FILTER, an instrument for
reading the receipts, never a claim about SAT or circuits. A rung that fails is a banked
negative. The toy/filter status is explicit throughout: every receipt is a TOY-LANGUAGE
receipt (H-ENC undischarged), the certificates are per-n nonuniform point sets (H-UNIF), S4
is NOT re-opened.**

---

## 1. WHERE THE LADDER STANDS

The invariant-side's step machinery now exists at three rungs, in the SAME shape:

- **S0 (Block5c/5d/5e):** `CertInvC` / `defPairF` / `errsSet`, the condition-F biconditional,
  `SelC` + `trackInvC_all_conditional`, and the Route B scaffold (the tower + OFF-ball
  forcing shape, the D1/D2/D3 helpers keyed to the sweep data).
- **S2 (Block5f, BR3-d):** the mirror over the RICH encoding, zero sorries: the transfer
  engine `evalRich_congr_head`, `errsSetAC0`, `defPairF3_iff`, the step
  `certInvAC0_extend` (closed, conditional on exactly the selection load `hF`), `SelAC0`
  + both conditional closures from the banked bases (`trackInvAC0_zero` / `trackInvAC0_one`).
- **The transports are exact** (Bridge.lean BR2; BridgeAc0R's `resistsRich_of_resistsC`,
  pointwise eval identities, no approximation) **and the receipts bank per-window via the
  pipeline** (the S0 windows n = 12/14/16 at the LP-duality tier; the S2 windows n = 6/8
  enumerated exactly, the sweep's 6 runs all WITNESS with the instrument validated by the
  flatten-shadow check).

What S3 adds is NOT a new kind of machinery: the step's spine (errs-set, biconditional,
selection load, conditional closure) is class-agnostic in FORM. What S3 adds is THE CLASS:
the step's quantifier currently ranges over `Ac0Rich` (a flat gate list over literals), and
the P vs NP question quantifies over the general De Morgan DAG. This document prices that
quantifier change.

## 2. THE CLASS GAP (the honest core)

What a general s-size DAG circuit can do that the S2 depth-3 rich class cannot:

**(a) THE DEPTH IS UNBOUNDED (the DAG's topology free).** `Ac0Rich` is depth 3 by
construction: literal gates, one middle layer, top OR. A DAG composes to depth d, and the
d-layer composition compounds multiplicatively (a gate whose fan-ins are themselves gates
reads a support that is the union of its fan-ins' supports). OPEN QUESTION (the depth
transfer): the engine `evalRich_congr_head` consumes only wire-agreement per gate, so the
congruence half plausibly survives depth (agreement propagates layer by layer); what is at
risk is the ONE-STEP forcing geometry: the misclassification transfer
(`misclassR_of_pairLock`) is a single head-lock hop from tip to ball, and the tower +
OFF-ball structure is depth-3 geometry. Does the selection's misclassification clause
survive a depth-d attacker, or does the transfer need a new structure per depth?
**Falsifier:** a depth-4 DAG circuit correct on a candidate certificate family at a window
where the depth-3 receipt stands (the H-TRANS falsifier, measured at depth 4).

**(b) THE GATES SHARE FAN-OUT (the DAG's re-use).** `Ac0Rich` is FORMULA-shaped: every
middle gate reads input literals directly and is consumed exactly once (by the top OR), so
`rich_decomp` holds (PROVEN): an (s+1)-gate object IS one head gate + an exactly-s-gate
rest, mirroring the DNF's `t :: rest`. A DAG gate's output can feed MANY consumers, so
removing a shared gate does not leave an s-gate DAG computing the rest: **the cons
decomposition is FALSE in general at S3.** OPEN QUESTION (the decomposition transfer):
condition F (`defPairF3`) and the step's dichotomy half (`defeats3_or_witness3` ->
`certInvAC0_extend`) are typed against the cons shape. Does a replacement decomposition
exist (a topological cut of the DAG: the shared sub-DAG below the cut + the head), and does
the cut's size bookkeeping stay exact? **Falsifier:** an (F)-pair-shaped attack at a DAG
where every gate is shared, so no cons decomposition and no exact-size cut exists.

**(c) NOT-GATES AT INTERNAL POSITIONS.** Per-gate, the S2 rich class is ALREADY more
general than De Morgan: a `MidRich` gate is an ARBITRARY Boolean function of its support
(the 2^w-row truth table), i.e. itself a De Morgan circuit of size O(2^w), with the price
already carried by the exact flattening (`s * 2^w`). So (c) is NOT a per-gate gap; the gap
is (a) + (b): the COMPOSITION DEPTH and the SHARING. OPEN QUESTION (the composition
transfer): the resistance clause is worst-case pointwise, so only EXACT simulation
transports (the rung paper-form's disallowed-approximation rule); does the certificate's
errs-set argument transfer through composed NOT-placement, or does the certificate need new
structure? **Falsifier:** a size-s DAG with internal NOTs correct on the candidate family
at a window where the S2 receipt stands, at sizes inside the receipt's budget.

## 3. THE LIFT MECHANISMS (the candidate routes, priced)

**Route A (the simulation route).** Every s-size depth-d DAG is COMPUTED by an S2-class
object of size s' = the flattening's blow-up. The honest exact form in the banked
vocabulary: compounding layers square the table (a gate over j fan-ins of per-layer
support w reads support up to j*w, its table up to 2^(j*w) rows), so d layers flatten to a
depth-3 rich object of size up to roughly s * 2^(w * f^(d-1)) at fan-in f: **the DAG's
price is exponential in the composition depth.** The transport direction is CORRECT (class
inclusion + an eval identity, arm-free): if the certificate resists every flattened object
of size s', it resists every s-size DAG whose flattening fits. **What it does NOT give:
the unblown class.** The banked receipts' budgets are tiny (A5 at fan-in 2, Cert5 at 5,
A3set at 1, the pipeline's weak-duality receipts at higher s on the S0 side), so Route A
covers only DAGs whose blow-up fits the budget: resistance weakens exponentially per unit
of DAG size s. Route A is the honest LIFT of existing receipts, never a pricing of the DAG
class itself.

**Route B (the direct antichecker route).** The certificate family resists general DAG
circuits DIRECTLY: the witness-set, census-shaped form the substrate plan named (its BR4).
What the certificate structure needs: the errs-set argument's transfer to the DAG's
shared-fanout topology. THE KEY QUESTION: does the tower + OFF-ball structure survive, or
does the general class's sharing break the packing structure? The engine half survives by
form (a DAG gate also reads only its fan-in wires, so the congruence argument re-derives);
the geometry half is exposed exactly as the substrate paper-form's H-TRANS states it: the
forcing shape (the repair leaves a free bit, the free bit lands in the ball) is depth-3
DNF-geometry, and a general circuit can cover the tip and the ball simultaneously.
**Falsifiers:** (1) a size-s DAG correct on the candidate family at a window where the
restricted receipts stand (H-TRANS at S3, measured); (2) the packing break: an attack
covering the tower tip AND its OFF-ball at size s where the S2 receipt's selection needed
them separated; (3) the no-cut falsifier of section 2(b).

**Route C (the S2-ladder route).** Iterate the depth-widening rung by rung (depth 4, depth
5, ...), one receipt class per rung per the substrate discipline: the honest incremental
ladder to S3. Each rung's price = THE PLACEMENT CONDITIONS' EVOLUTION. The realized escape
grows with the depth: the rows' datum at depth 3 is `P_gate = 7 > two_k_deep = 6` at n = 8
(ONE cover gate reading past the tip, kernel-banked as `escapeGate`; at n = 6 the escape is
NOT realized, P = 2 = two_k_deep), and the D1' verdicts are FALSIFIED at EVERY sampled k
(the falsifier counts 26/11/2 across k = 1/2/3 at n = 8, s = 2). The shape: the greedy
covers already walk the wire frontier (steps 5-9 read wires 4, 5, 6, 7), so at depth d the
expectation is that cover gates read past 2k ROUTINELY (at n = 8, past wire 6 out of 8:
nearly the whole width), the placement dodge excludes the escape gates by form
(`HeadLockedAtS2`), and the honest price per rung is whether the dodge leaves any (F)-pairs
at all. Route C prices that, rung by rung, before the DAG is faced at once.

## 4. THE BARRIERS POLICING (the substrate discipline, sharpened for S3)

- **NATURAL PROOFS, AT ITS SHARPEST.** At S3 a constructive large useful property over the
  function space would interact with PRGs, so the discipline's rule is absolute here: the
  receipts are for the FIXED toy language SAT_n-toy's witnesses (explicit point sets,
  pointwise eval, H-CONSTR carried), NEVER the property form. THE DRIFT-FALSIFIER RESTATED
  FOR S3: a receipt at S3 phrased as a property of functions (any quantification over the
  function space {0,1}^n -> {0,1}, any distinguishing/largeness condition, any random-f
  reading) is REJECTED AT REVIEW, exactly as the substrate paper-form rules. The witness-set
  form is the deliverable; the drift toward the property form is itself a falsifier.
- **ALGEBRIZATION (the exposure is the LP arm).** Route-by-route: the pipeline's
  weak-duality receipts (the packing-mass tier) are the LP arm, flagged even demediated;
  Route A's transport is arm-free (class inclusion + eval identity) but INHERITS the arm
  through consumption: an S3 clause resting on LP-carried S0 receipts is only as structural
  as what it consumes, and is flagged LP-arm-carried above S1 per the substrate rule (it
  banks as an instrument reading, not a structural finding). Route B is Route-B-shaped
  (combinatorial forcing carries the load, per the trackinvc verdict), which is exactly why
  the ladder wants Route B alive at S3: it is the only route whose load is not the LP arm.
- **THE FORMULA-VS-CIRCUIT DISTINCTION'S ROLE.** The S2 class is formula-shaped (section
  2(b)); the sharing is where the class crosses to circuits. The honest statement of what
  changes: at S2, size is additive per cons (one head + an exactly-s rest, `rich_decomp`
  PROVEN) and every gate's output is consumed once; at S3, gates consume gate-outputs, size
  stops decomposing by cons, and an s-gate DAG can compute functions of formula size
  exponential in s. Every downstream consumer of the cons shape (the dichotomy half of
  `certInvAC0_extend`, condition F's pair form, the selection load `hF`'s typing) needs a
  replacement at S3, and whether the witness-set certificate survives that replacement is
  Route B's open question. THE CROSSING'S PRECISE LOCATION: the first gate-wire.
- **Relativization / Pich-Santhanam.** Not touched, as at every prior rung: no oracle
  quantification, no diagonalization, no hypothesis of a proof-system-to-circuit
  implication anywhere in the ladder.

## 5. THE INCREMENTAL RECEIPT LADDER (the concrete sub-goals, in order)

- **S3-D1: THE DEPTH-4 CLASS'S STEP MACHINERY (BR3-d's mirror at depth 4).** Statement: the
  depth-4 encoding (a second gate layer over `MidRich` gate-outputs, top OR) + the
  condition-F analogue + the step + the `SelD4` packaging, mirroring Block5f verbatim with
  the class widened one layer. THE PLACEMENT CONDITIONS' EVOLUTION priced from the s2_sweep
  datum: at depth 3 the escape is realized at n = 8 (P = 7 > 6, one gate past the tip) and
  NOT at n = 6; at depth 4 the escape-shape expectation is per Route C (past-2k reads
  routine), and D1's placement hypothesis-form is stated depth-conditionally in k, never
  flat, with the escape exhibit re-derived at the new layer. DEPENDS ON: BridgeAc0R +
  Block5f (the rich engine, the errs-set layer). FALSIFIER: a depth-4 cover gate reading
  wire >= 2k at a sampled k where NO k survives the dodge (the placement hypothesis dying
  outright, a banked negative), and the H-TRANS-at-depth-4 falsifier of section 2(a).
  PRICE: 2-3 sessions to state (the encoding, the congruence over two layers, the step +
  packaging), census-gated and open-ended to discharge.
- **S3-D2: THE SHARING'S INTRODUCTION (the first genuinely circuit-shaped class).**
  Statement: a two-gate DAG whose gate-1 output feeds gate-2 (the first gate-wire), the
  congruence engine re-derived over the gate-wire (agreement on input wires forces
  agreement on gate-1's output, hence on gate-2's evaluation), and THE ERRS-TRANSFER'S
  HONEST TEST: does condition F survive without `rich_decomp`'s cons shape, via a cut
  decomposition? DEPENDS ON: S3-D1's engine work. FALSIFIER: an (F)-pair with no
  cons-or-cut decomposition at exact size (section 2(b)); a shared-gate cover correct on
  the candidate family where the S2 receipt stands. PRICE: 2 sessions to state (the
  gate-wire encoding + the congruence + the decomposition's honest replacement attempt);
  the replacement's failure is a banked negative that prices Route B's geometry honestly.
- **S3-D3: THE GENERAL DAG STATEMENT (the witness-set form).** Statement: the G_CKT schema
  censused at the toy ground (the BR2/BR4 template: enumerate, dedup by function,
  target-check at n <= 5, the catalog wall), census-shaped receipts ONLY, never claimed.
  DEPENDS ON: S3-D1 + S3-D2 landing the schema's clauses on the restricted substrates.
  FALSIFIER: a size-s general DAG correct on the candidate family at a window where the
  restricted receipts stand (the substrate paper-form's BR4 falsifier, measured). PRICE:
  the census instrument first (harness session), then per-window receipts at the census's
  windows; NO bound is claimed, the deliverable is the census + the named exposure.

## 6. WHAT THIS DOCUMENT DOES NOT CLAIM

- This is a FILTERS-level plan. No P vs NP claim is made, implied, approached, or priced.
  The toy/filter status is explicit: every receipt below S3-D3's census is a TOY-LANGUAGE
  receipt (H-ENC undischarged), the certificates are per-n nonuniform point sets (H-UNIF:
  no generator, no uniform family, the Kabanets-Cai hinge not triggered), and S4/TC0 stays
  deprioritized with no receipt class opened.
- Route A does NOT give resistance against the unblown class: it lifts existing receipts at
  the blow-up's price, exponential in depth, and the covered DAG class shrinks accordingly.
- No placement hypothesis is a theorem: the rows FALSIFY the depth-3 placement datum at
  every sampled k, the dodge is priced (the escape gates fall outside the hypothesis's
  reach), and the discharge of any `Sel*` packaging is census-gated and open.
- THE BARRIERS MAY STOP THE LADDER AT ANY RUNG: natural proofs cap S3 (PRG-dependent), the
  LP-arm flag caps the algebrization-exposed receipts' structural banking above S1, H-TRANS
  may fail at depth 4 or at the first gate-wire, and the drift-falsifier polices the S3
  statement form itself. Any such stop is a BANKED NEGATIVE FINDING: the rung, the
  substrate, the falsifier that fired, recorded in the record exactly as the TrackInv
  refutation, the stall-failure refutation, and the F1-F6 apparatus were.
- No DEPRIORITIZED item is re-opened, and no rung's content is claimed at a rung above it.

*The circle is unchanged. Toy-and-filter work only; every route, class, price, placement
datum and schema above is a FILTER on the receipts and the rows, never a claim about SAT or
circuits.*
