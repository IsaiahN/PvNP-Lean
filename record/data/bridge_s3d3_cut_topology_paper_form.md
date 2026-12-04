# B6 / S3-D3 - THE CUT/TOPOLOGY SIDE'S PRICING - the paper-form
## pricing the S3-D3 session's shape: the DAG class's resistance/selection machinery with the TOPOLOGY priced, not the function side (per DAGSWEEP's census)

**Provenance:** `LeanReceipts/LeanReceipts/Block5h.lean` (B5H, S3-D2, BANKED,
zero sorries) is the bank this document prices from: the DAG encoding (`DagGate`
= `leaf (g : MidRich)` | `ref (j : Nat)`, the sharing's ATOM; `Ac0Dag` =
`(gates, outs, houtb, hwf)` with the references pointing STRICTLY EARLIER;
`dagSize` = the gate count, the SHARED gates counted ONCE); the
no-cons-decomposition theorem (`no_cons_decomp`: the exhibit `sharedEx` =
`[leaf g0, ref 0, ref 0]`, outs `[1, 2]`, admits NO head+rest decomposition at
any rung — the shifted image never contains `ref 0`); the honest test's
outcome (`cutTransfer_breaks`: the S2 backward direction REFUTED at the cut
form — the cut's gate NOT WIRED to the top, the cut fires on the certificate's
ON point while the circuit says FALSE); the congruence engine surviving the
sharing (`dagLookup_congr`, `evalDag_congr_leaf`); and the named missing
piece: a wiring/reachability side condition with NO S2 counterpart.
`record/data/dag_sweep_results.json` (DAGSWEEP, 18 rungs at n = 4/5): the
sharing's power is TOPOLOGICAL not FUNCTIONAL (the ref is a pure alias per the
banked `dagGateVal_ref`; every strict-shared structure functionally absorbed,
absorption mismatches 0; ZERO savings in every rung's covers), and the genb
bracket's collapse datum: lifting the leaf-support/OR restrictions COLLAPSES
the toy (a full-correct genb DAG circuit at size 2, at n = 4 and n = 5).
`bridge_s3_pricing_paper_form.md` names the crossing's map (the cons shape lost
at the first gate-wire, the topological-cut replacement named); `Block5f/5g/5i`
supply the S2-side's machinery the mirror consumes.
**FILTERS-LEVEL PLAN ONLY. There is NO P = NP claim and NO P != NP claim of any
kind here or downstream; every schema, predicate, route and price below is a
FILTER, an instrument for reading the receipts and the rows, never a claim
about SAT or circuits. A rung that fails is a banked negative. Every receipt is
a TOY-LANGUAGE receipt (H-ENC undischarged), the certificates are per-n
nonuniform point sets (H-UNIF).**

---

## 1. THE TARGET (the S3-D3 statement's honest shape)

DAGSWEEP's census settles the shape question the pricing paper-form left open:
the pricing goes to the CUT/TOPOLOGY side, not the function side.

- **THE REF IS A PURE ALIAS.** A `ref` gate's value = the referenced gate's
  value at zero extra size (`dagGateVal_ref`), so fan-out sharing adds NO
  functional power: every strict-shared structure (the `(leaf, ref 0, ref 0)`
  type at n = 4, 70 syntactic instances) is functionally absorbed by its
  ref-free form (absorption mismatches 0 across the exhaustive n = 4 check),
  and ZERO savings appear in any of the 18 rungs' covers.
- **THE CLASS IS CENSUS-COINCIDENT WITH THE OR-FORM.** The bank imposes NO cap
  on `outs`, so the banked class at <= 3 gates = the OR over any subset of the
  gates' resolved leaf-values: the DAG machinery reads the same toy functions
  the census already knows.
- **THE NEW CONTENT IS THE WIRING.** B5H banked the two sides of the crossing:
  the sharing is topologically NEW (`no_cons_decomp`: the consumers' chains run
  THROUGH the shared gate; removing it leaves the edges dangling) and
  functionally INERT (the census). The transfer that breaks
  (`cutTransfer_breaks`) breaks on a WIRING fact (the cut's contribution
  reaches the top only through the consumers' chains), never on a function
  fact.

So the S3-D3 statement the cut/topology session must deliver is: **the
witness-set resistance machinery over `Ac0Dag` with the TOPOLOGY priced — the
reachability/wiring side condition named, the cut-form condition-F repaired,
the step's spine mirrored at the DAG class — all at the BUDGETED sizes, where
the census stays alive.** The session does NOT deliver a functional
generalization (there is none to deliver — the class is functionally the OR
census at the budget), any asymptotic reading, any bound.

## 2. THE CUT FORM'S REPAIR (the named requirement)

`cutTransfer_breaks` demands: the cut's contribution must REACH the top. The
candidate predicate forms, priced:

- **(a) THE REACHABILITY FORM.** `ReachDag c j := j ∈ some consumer's chain to
  a designated output`: a cut gate at index j is admitted only if a resolution
  chain `ref j -> ... -> ref i -> outs` connects it to a member of `c.outs`.
  At the banked encoding this is decidable on the gate list alone (the refs
  are absolute indices, strictly earlier, so the chain search terminates) —
  NO eval, no certificate, no input quantification. S2 never needed it because
  `evalRich_pairCirc` ORs two independent evals; this predicate is the
  topology's first appearance in the machinery. **PRICE: LOW (~1 session);
  falsifier: a reachable-but-masked cut exhibit — a cut gate wired to the top
  through a consumer whose leaf is constant on the point, so the reachability
  holds and the defeats clause still fails (kernel-checked as the (b) form's
  motivation).**
- **(b) THE WIRING FORM.** The cut's fires propagate: cut-valued-true implies
  the top's value changes unless masked. Pointed form: for the certificate's
  points, `evalDagCut S c a = true -> evalDag c a = true` (the cut's firing on
  a cert point IS the top's gain there). **PRICE: it closes the transfer BY
  CONSTRUCTION — under it, the cut's firing on an ON point forces the circuit
  TRUE there, exactly the S2 defeats clause's shape; falsifier: it is
  eval-defined, so it is not a topology predicate — stated unpointed (over
  all inputs) it has no discharge route, stated pointed it is cert-relative
  and the bookkeeping must carry the point. THE PRICED ROLE: the discharge
  test, never the stated condition.**
- **(c) THE MUX/DECOMPOSITION FORM.** Split the DAG at the cut into two full
  residual DAGs (the cut-false residual `evalDagCut S c a`, already banked;
  the cut-true residual by the mirrored forcing) and state the pair's eval as
  the mux: the top = the residual under the cut gate's own value, the S2
  pointwise identity's honest analogue. **PRICE: HIGH — the mux DUPLICATES the
  shared sub-DAG below the cut, so the bookkeeping stops counting shared gates
  once (`sharedEx_size` = 3, counted ONCE, is lost), and must be re-stated
  per-copy (§3's lever is where this prices). Falsifier: a mux-form (F)-pair
  whose bookkeeping exceeds the budget at every copy-splitting.**

**THE RECOMMENDED FORM: (a) as the named side condition** (the reachability
predicate over the gate graph, kernel-checkable with no eval), **with (b)
pointed as the discharge test** (the transfer closes conditionally on the
cert-point wiring) **and (c) priced, not primary** (the bookkeeping's price is
real and measured by §3's lever). The repaired condition-F candidate is then:
`defPairFdag` + `ReachDag` + the pointed wiring gloss — stated, never claimed.

## 3. THE TOPOLOGY-SIDE'S PRICED CONTENT

- **THE SHARED GATES AT THE BUDGETED SIZES.** The genb bracket's collapse datum
  is the budget's role made empirical: the genb variant (a gate = a truth
  table over <= 2 ins, each in a raw wire or a ref — the minimal
  generalization lifting the leaf-support/OR restrictions) collapses the toy
  at size 2 (a full-correct genb circuit at n = 4 AND n = 5), while every
  banked-encoding rung stands WITNESS. THE BUDGET IS THE WIRING-HARNESS: the
  banked leaf-restriction is what keeps the census alive at the windows, so
  the DAG class's statement is honest ONLY at the budgeted forms; the
  restriction-lifted forms are the labeled bracket on the far side, banked as
  the COLLAPSE rows.
- **THE COMPOSED-SIZE MEASURE (the pricing's named lever).** `dagSize` counts
  shared gates ONCE; the cut form's bookkeeping (`cutRestSize`, closing at
  s = 2 in the breakage exhibit) counts the NON-cut gates. The composition's
  price is carried by the measure, not by a blow-up: the session's lever is
  what the bookkeeping counts (the non-cut gates under the
  reachability-filtered cut), and the (c) form's mux is priced as the lever's
  doubling. No flattening, no exponential blow-up enters the primary price —
  the topology prices through the count.
- **THE HONEST BOUNDARY.** At the unbounded/unbudgeted forms the class
  coincides with the OR-census (the bank's no-outs-cap reading, DAGSWEEP's
  primary rows): the DAG machinery at the budget reads the toy functions the
  census already banked, and the only content the topology adds at those forms
  is the cons-decomposition's FAILURE (`no_cons_decomp`) — a structural fact
  about the gate lists, not a functional fact about the class. Below the
  budget the machinery is the S2 mirror; above it the toy collapses (genb);
  the session's statement lives exactly between.

## 4. THE SESSION'S DECOMPOSITION (the priced pieces, each with its falsifier and cost)

- **PIECE 1: THE REACHABILITY PREDICATE.** `ReachDag c j` over the banked gate
  list (the chain search through the strictly-earlier refs, terminating by the
  topological order). **Falsifier: the reachable-but-masked cut exhibit
  (§2(a))** — a kernel-checked exhibit where the reachability holds and the
  defeats clause still fails. **COST: ~1 session.**
- **PIECE 2: THE REPAIRED CUT CONDITION-F.** `defPairFdag` (banked) +
  `ReachDag` + the pointed wiring gloss, with the errs-set `errsSetDagCut` and
  the cover `coversEdag` mirrored mechanically; the repaired biconditional's
  shape, conditional on the selection load, never flat. **Falsifier: the
  breakage exhibit re-fired through the repaired form — cutEx's cut gate
  reaches NOTHING (no consumers), so `ReachDag` excludes it and the repair
  must close on cutEx; if it does not, the repair is misstated (a banked
  negative).** **COST: 1-2 sessions.**
- **PIECE 3: THE DAG-CLASS STEP MACHINERY.** The step mirroring Block5f/5g's
  shape at the `Ac0Dag` class — the errs-set with both membership directions,
  the repaired condition-F biconditional, the extension step conditional on
  exactly the selection load, the congruence engine consumed from B5H
  (`dagLookup_congr` — the engine half is BANKED, the step's dichotomy half is
  the new work). **Falsifier: the dichotomy half dying at the shared class —
  an (F)-pair at a DAG where every gate is shared (the pricing's §2(b)
  falsifier shape, now with the repaired form available) where no cut +
  reachability carries the extension.** **COST: 2-3 sessions.**
- **PIECE 4: THE SELDAG PACKAGING.** `SelDag` mirroring
  `SelAC0`/`SelAC0Batch` (Block5f/5i's shape) at the repaired cut form: the
  batch condition + the elimination + the conditional closures
  (`trackInvDag_all_conditional` and the from-one form), keyed to the
  reachability-filtered load. **Falsifier: the selection load unformalizable
  at the cut form — the batch condition's data-matching
  (`selAC0Batch_dataMatched`'s analogue) finding no cut-shaped data to
  match.** **COST: 1-2 sessions.**
- **PIECE 5: THE CENSUS INSTRUMENT'S EXTENSION (the depth/budget variations).**
  DAGSWEEP's harness extended with the depth variation and the budget ladder
  (s = 1..3 at the banked encoding, the labeled genb rows at the lifted
  forms), the sharing flags (strict/graph/saving) carried per rung.
  **Falsifier: a budgeted rung collapsing like the genb rows (a COLLAPSE
  verdict inside the banked encoding's budget), or a cover event with strict
  sharing and nonzero saving (the census's zero-savings reading falsified at
  a new rung).** **COST: 1 harness session, then per-window.**

## 5. WHAT THIS DOCUMENT DOES NOT CLAIM

- This is a FILTERS-level plan. No P vs NP claim is made, implied, approached,
  or priced. Every receipt is a TOY-LANGUAGE receipt (H-ENC undischarged), the
  certificates are per-n nonuniform point sets (H-UNIF), and S4/TC0 stays
  deprioritized with no receipt class opened.
- **S3 ROUTE B'S CERTIFICATE-SURVIVAL QUESTION STAYS OPEN** (the pricing's
  named open item, carried verbatim): whether the witness-set certificate
  survives the REPAIRED cut form (cut + reachability + the pointed wiring
  gloss) is exactly what the pieces above state the machinery for — the
  sessions deliver the machinery, never the survival.
- The functional inertness of the sharing is a CENSUS READING at the windows
  (n = 4/5, <= 3 gates), not a theorem about larger budgets; the budget is
  the statement's boundary and the collapse rows are the boundary's other
  side.
- THE BARRIERS' POLICING IS UNCHANGED: the natural-proofs discipline (the
  receipts for the fixed toy language's witnesses, never the property form;
  the drift-falsifier rejects any function-space quantification at review),
  the LP-arm flag on algebrization-exposed receipts' structural banking above
  S1, and no oracle quantification, no diagonalization, no
  proof-system-to-circuit hypothesis anywhere.
- THE BARRIERS MAY STOP THE LADDER AT ANY RUNG: any piece's falsifier firing
  is a BANKED NEGATIVE FINDING, recorded in the record exactly as the
  `cutTransfer_breaks` refutation was.

*The circle is unchanged. Toy-and-filter work only; every predicate, form,
lever and price above is a FILTER on the receipts and the rows, never a claim
about SAT or circuits.*
