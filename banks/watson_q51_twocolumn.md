# Q51 - THE WRAP LEDGER, TWO-COLUMN DISCIPLINE (the draft Q31's finalization consumes)

FIVE-LINE HEADER:

- **DECIDES:** the wrap's sentence grammar. Every sentence in Q31's wrap about a claim
  is either (a) a HELD-column sentence, which may state plainly AT ITS NAMED SCOPE,
  or (b) a PRICED-column sentence, which MUST carry evidence + falsifier + dependency
  or get cut. If a priced claim's ground-payment lands on the record, the row promotes
  and its grammar may change; nothing else moves columns. (A = B check: without this
  the wrap is one column wearing two names - which is exactly the projection the
  refuter cuts.)
- **HOURS:** a document pass over banked material only; no builds, no new measurements.
  The three gates (N1, the report, the supply numbers) land in the MAIN session; this
  draft does not wait for them and does not treat them as banked.
- **PRIOR CASE:** Run 738's terminal-receipt ruling (the ground-payment decomposition:
  the per-artifact receipt shape, kernel-checking at the certified axiom norm, the
  ground-decides rule, the THE_FORMULA chain); Run 795's consolidation sweep (the 41
  headlines, zero deviations, the audit class); Run 876b's standing-audit upgrade
  (tripwires that revoke and re-run); N1's draft (the grep-verified separation, the
  named-not-minted clause fill); Run 810/873's named-not-minted convention.
- **ANALOGUE:** a bank's ledger - a credit is posted in the settled column only on
  cleared settlement; everything else sits in the pending column with its settlement
  terms written on it. The membrane (Fig 4) makes the same move: what crosses has a
  round trip or it does not cross.
- **LIMIT:** the assignment test is O(1) per row - one receipt lookup on the record,
  not a judgment call at use time. At ten rows or ten million, the cost stays flat:
  the ledger never re-litigates a banked row; it only classifies new ones. NO P=NP OR
  P!=NP CLAIM anywhere in this document - the wrap states the boundary honestly; that
  IS its purpose.

---

## 0. THE INTEGRITY RULE (the user's ruling, verbatim - FROZEN)

> THE WRAP DOCUMENT IS TWO-COLUMN, AND NOTHING PROMOTES BETWEEN COLUMNS WITHOUT A
> GROUND-PAYMENT ON THE RECORD.

**THE REFUTER (FROZEN):** ANY WRAP SENTENCE STATING A PRICED CLAIM IN HELD-COLUMN
GRAMMAR (NO HEDGE, NO FALSIFIER, NO DEPENDENCY NAMED) IS A PROJECTION AND GETS CUT.

Operating consequences, stated once:
1. Held-column grammar = plain assertion + named scope + the receipt citation.
2. Priced-column grammar = assertion + "priced:" + evidence + falsifier + dependency.
   A priced sentence missing any of the three parts is a projection and is cut.
3. The direction of travel is one-way: priced -> held requires a ground-payment
   (Section 5). Held -> priced happens only when the receipt's named falsifier fires
   or the receipt is retracted - the record's RETRACT/KILL machinery owns that; the
   ledger follows the record, it does not lead it.
4. The filters remain filters; the kernel is the arbiter. No ledger sentence mints.

---

## 1. THE ASSIGNMENT RULE (the kernel-paid test)

A claim row is **HELD** iff there exists on the record a certified receipt **whose
statement IS the claim** - i.e. the receipt, read by itself, asserts the row's content
at the row's scope. Admissible receipt classes, per the record's own stamp machinery
and Run 738's decomposition:

- **(R-K) kernel receipts:** a Lean theorem/olean landing at the certified axiom norm
  [propext, Classical.choice, Quot.sound] or leaner, zero sorryAx, axiom-audited.
- **(R-F) frozen-registration live receipts:** a live check run against a
  registration frozen byte-identical BEFORE the run, with the pre-registered refuters
  honored (the attempt norm; Runs 865/872d/873b).
- **(R-M) measured receipts over banked instances:** an exact, doubly-computed or
  exhaustively-pinned measurement over named banked cells, with the falsifiers
  pre-registered (the Q34/Q47/Q37 pattern).

Everything else - audit verdicts, design passes, classifying passes, diagnoses,
summaries over receipts, awaited watchers, ontology/convention claims - is **PRICED**:
the receipt covers only ADJACENT evidence, and the row itself names the falsifier and
the dependency instead of borrowing held-column grammar.

Scope rider (the rule that keeps the held column honest): a held row is held AT THE
RECEIPT'S SCOPE. The receipt's scope line is part of the claim. The extension of the
claim beyond the receipt's scope is a DIFFERENT row, and it prices.

---

## 2. THE HELD COLUMN

Every row: the claim stated exactly; the receipt class; the receipt.

| # | Claim (stated exactly, at scope) | Class | Receipt |
|---|---|---|---|
| H1 | The 41 headline theorems of the instrument are kernel-certified on the final state, zero axiom deviations. | R-K | Run 795 (the consolidation sweep Run 794: 41 headlines, zero deviations); the four windows wired end-to-end; the U_CERT split; the falsifier map. |
| H2 | mu_C's theorems: subadditivity under disjoint AND (muC_andMonos_le) and under XOR at comm_rank >= 2 operands with xorBlockSumBound (muC_xorMonos_le, the named scope hypotheses visible in the statements); the circuit/size theorems (muCCircuit, muCAnf, muCSize, anf_card_le, logb_commRank_le_csize); the Stirling window; the class table. | R-K | Run 873 (MeasureMuC.lean; 31 entries, everything depends only on [propext, Classical.choice, Quot.sound], NO sorryAx). The two named hypotheses stay NAMED, per the named-not-minted convention - they are held AS hypotheses, not as unconditional claims. |
| H3 | The covering lemma: the family-agnostic pigeonhole accumulation (pigeon_finset_family) -> minhit (k <= |wit|) -> no_correct_family / no_correct_all / no_correct_s - ONE per-structure check (plantedCheck) decides the NO side under all four consumption forms at once. | R-K | Run 874b (CoveringLemma.lean, 31 theorems, zero sorry/admit/native_decide). |
| H4 | The toy instance and its receipts: the (0,0) carrier 1011100111010011, the 9 landed gammas, labels kernel-checked, L0 discharged (toyCert_L0), TOY_INSTANCE replacing the 39,203-enumeration by the pigeonhole, toy_minhit_tight (min-hit 9 TIGHT both directions), toy_enumerated_killed (all 39,203 killed), toy_plantedCheck. | R-K | Run 874b (items 3-4 of the build). |
| H5 | Attempt 3's coverage verdict: 340/340 emissions at the C3b minimum carrier - all 85 dark (0,0) cells emit via the stage-1 packing form (9 pairwise-disjoint difference sets, k = 9 = s+1 exactly), all 255 Attempt-2 emissions verbatim, the 5 length-14 cells lifted to n=15 with min-hit 9 intact; the family witness-balanced 85/85/85/85; S1/S2/S4 clean. | R-F | Run 873b (wf_registration_v3.json frozen FIRST, byte-identical across both passes; the bug1 log kept; S2 exhaustive both directions per emission). |
| H6 | The verification scheme: the independence/budget leaf is a FORALL-THEOREM paid ONCE at the lemma layer (IndepAll instantiated at the circuit class forces D_j = diffZ(y_j) by a two-line uniform theorem); the packed-cover leaf is the WITNESS-SHAPED leaf (Q7's cover-number certificate shape); the per-structure check verdicts (classification_main) are the consumption contract. | R-K | Run 874b (classification_main) + Run 875b(a)(b) (the discharge; both landed theorems). |
| H7 | The falsifier map: w=3 FALSE (probeW3_refuted), w=2 TRUE (datumW2), the width boundary PROVED (widthBoundary62), the certified tautology as the slot-8 falsifier, allErrAtP_win6s2_refuted, censusDodgePair62. | R-K | Run 795, item 3 (the falsifier map is the kernel's own output, not a reading). |
| H8 | The substrate closures: the window-family induction's capstone UNCONDITIONAL (the critical path closed; PadSlotAll slot closed for the s=2..5 packing family); the termSat evaluation equivalence UNCONDITIONAL; the EF toy's size-separation datum; the coverage-form family (37 theorems + 7 defs, zero sorryAx) with the cov_flip_dichotomy banked as THEOREM. | R-K | Runs 820, 818, 863 (and Run 815b-820's chain). |
| H9 | The mu_C boundary measurements AT SCOPE: comm_rank = 1 at every cut of every carrier, mu_C = the wire term alone (1.732-2.449), at/below the trivial bound and 3-5x below the carried certificate floor s+1 = 9 - at the 340/340 emissions under the RULING semantics; the certificate-lane readings (mu_C_cert 10.000 / 12.564569) as measured. | R-M | Runs 874 (Q16) + 875 (Q25, 340/340), the verbatim harness, the ruling semantics (Run 868). Held at the emissions; the measure's reach beyond them prices (P6). |
| H10 | The supply numbers AT SCOPE: m = 9 exact at the gate keying; the demand 2s+1 = 17; the deficit d = 8 declared, class-wide across all 6 tie sets / 18 fitting arrangements (M = 9 = tau = 9 at every arrangement); n-stable total across the (16,9),(17,9) curve; the sharp keying closed at TS1-TS3, d_sharp = 0 at the repaired lifted carrier. | R-M | Runs 877 (Q34: doubly computed DP + DFS, tau exhaustive), 879b (the n17 probe, five of six checks held exactly, the one firing corrected and banked), 879c (Q47, the refuter honored, nu = tau at 18/18), 882 (Q37, the repair, K1/K2 pass, 340/340 preserved). |
| H11 | The Q37 repair verdict at scope: the length-15 singleton repaired under lift-to-16 - supply restored, killing intact (min-hit 9 = s+1 tight, brute None, 0 gate-certifying cubes within 8 gates), K1 and K2 both pass, the Run-879b flip mechanism on its third replication (501 real flips, all boundary-spanning-symbol events). | R-F | Run 882 (q37_registration.json frozen Phase 0; the killing re-checked AFTER the supply computation per the frozen refuter). |
| H12 | The class verdicts at scope: the production side NP-type-absorbed, not avoidance-shaped; the design-time packing search NOT poly-proven and NOT avoidance-shaped (a set-packing feasibility search, NP-type, witnesses poly-checkable k + k^2); Trap A's two faces (design-time, production-time) both banked EMPTY on the T1-T5 inventory. | R-M | Runs 879 (Q36a), 881 (Q36, the document-only pass over banked numbers), 876 (Q45) for the barrier inventory feeding the classification. |
| H13 | The engineered sparse slice is the route's domain, named: the emission routes' domain is the partial specs at matched density, measure-zero in the function space - and the hardness is structure-robust (planted >= random 18/18, planted < random NEVER). | R-M | Run 878 (the term banked from Run 876's audit) + Run 872e (N4, the pre-registered prediction refuted, the law banked). Held as the measured law AT the matched cells; what it says about unsampled cells prices (P5). |
| H14 | The record's hygiene machinery itself: the honesty artifacts as first-class filter types, the typed RETRACT/KILL/LAW/RULING/CORRECT badges, the per-theorem axiom norms owned by the generated audit, the INTEGRITY: OK state (the defect's root cause = the checks' own parser's final-row slice; the data was always consistent). | R-K/R-F | Run 858 (the git-verified clean state, the fix banked); Run 795, item 8 (the hazard ledger). |

Held-column grammar reminder: each row above is assertable plainly IN Q31'S WRAP ONLY
WITH ITS SCOPE LINE ATTACHED. Stripping the scope is the commonest projection shape
(e.g. H10's d = 8 asserted without "at the gate keying, at the toy carrier and its
18 arrangements" becomes a universal claim no receipt made).

---

## 3. THE PRICED COLUMN - THE USER'S FIVE ROWS (drafted as given)

The user's five priced rows, in the user's own assignment, each with (i) the claim as
given; (ii) the evidence (banked material supporting it); (iii) the falsifier (named,
standing); (iv) the dependency (what ground-payment would promote it).

### P1. The framework's universal applicability (instances held, the forall un-paid)

- **CLAIM (as given):** the Tether framework applies across domains. What is HELD: the
  instances - the record's domain passes (the continent census, the theorem-class
  census's automation runs, the analogue traverse, the false-friend closures) each
  landed at named domains with verdicts. What is UN-PAID: the forall over all domains.
- **EVIDENCE:** the instance rows themselves (the census corpus; the per-domain
  verdicts each with its own prior case and refuters); the figures' operational
  vocabulary surviving every census so far.
- **FALSIFIER (named, standing):** a banked domain instance where the figures' reading
  demonstrably picks the wrong domain AND the re-census cannot repair it - recorded on
  the record as a domain-conflict entry (per the WATSON authority order: a conflict is
  reported, never averaged; a repairable pick is not a falsifier).
- **DEPENDENCY:** none of kernel type exists for a forall over domains. The only
  payment channel is the record's own ruling class: an explicit arbiter ruling banked
  with scope + falsifier (Section 5, channel (b)) - which holds it AS A RULING AT
  SCOPE, never in universal grammar. Until then the row prices permanently, and the
  wrap says so in priced grammar.

### P2. The minimum set's ontology (practice settled, ontology priced, arbiter = the physics community)

- **CLAIM (as given):** the minimum set's OPERATIONAL composition is settled in
  practice (the six roles, lockstep, unreachable-as-a-verdict - Fig 13's content, used
  throughout the record); the ONTOLOGY of the set (what the roles ARE, not what they
  DO) is priced; the arbiter for that ontology is the physics community, not the
  kernel and not the record.
- **EVIDENCE:** the record's working use of the six-role vocabulary across the runs
  without operational breakdown; the Analogue Traverse's mapping practice (actors /
  currency / anchor per domain).
- **FALSIFIER (named, standing):** a working deployment where the composition fails
  operationally - a needed seventh role, a lockstep break, an office (Fig 10) that
  cannot be filled without a verifier wearing the principal's clothes. Practically
  this would surface as a record entry, not a mood.
- **DEPENDENCY:** the arbiter's uptake - a ground-payment by the physics community
  (adoption with a stated convention). Not available to the kernel; not available to
  this session. The wrap states the row priced with the arbiter NAMED, which is the
  priced grammar's dependency slot filled.

### P3. The leaf's reachability (Layer 1 pending)

- **CLAIM (as given):** the WITNESS leaf is reachable. Layer 1 (the real-scale layer)
  is pending; the toy layer is DONE (H5) - and done is not reachable.
- **EVIDENCE:** the toy form complete at the record's own domain (Run 873b, 340/340);
  the print chain's last named gate cleared at the toy tier (Run 880); the supply
  numbers measured (H10); the class ledger complete with the residual named
  unambiguously (Run 881: soundness FREE / search OPEN / verification POLY /
  production NP-TYPE-ABSORBED); the repair verdict (H11).
- **FALSIFIER (named, standing):** the empty-search landing - the supply line's
  scale law completing as an obstruction theorem: packing-feasibility at the declared
  demand infeasible at scale, the deficit carrier-structural class-wide (already
  measured class-wide at the toy, Run 879c). The falsifier is STANDING: its
  completion is itself a bankable landing, priced as data, not a mood.
- **DEPENDENCY:** the supply line's ground-payment - a real-scale instance landing
  (Layer 1): the demand met at scale by a landed packing, certified per the attempt
  norm, stamped. Until then priced.

### P4. The mint's existence (the empty-search falsifier standing)

- **CLAIM (as given):** the open mint exists: an explicit mu with wire geometry,
  subadditive under disjoint AND/XOR, non-multiplicative, non-rank, size-bounded.
- **EVIDENCE:** the computed survivors with kill-data (comm_rank grows on the clause
  sums: 2/4/6 at (2,1)/(2,2)/(3,1), the corrected values, Run 859/866); node 3 closed
  AT THE GATE (Run 867: the certification task IS NP-decision at the calibrated
  presentations; the refuted oplusP link blocks only the circuit presentation, which
  the instrument never needs); the RULING semantics banked (Run 868); MeasureMuC's
  subadditivity theorems standing with their named scopes (H2).
- **FALSIFIER (named, standing):** the empty search - every route through the nodes
  dead: node 0's AND-power barrier (now COMPUTED kill-data at n=12, firing exactly at
  AND-power-3, Run 866; the derived exclusion: no polylog-weighted rank survives - the
  price must act on the log of the rank), node 2's wire-structure demand, node 3's
  class gate, the rank-1 XOR artifact's scope wall (Run 868, the sixth self-caught
  item, dated with the computation cited). Standing, symmetric: either landing is a
  landing.
- **DEPENDENCY:** a kernel landing of the mint - an explicit mu as a Lean def with its
  size-bound theorem at the certified norm, per the MeasureMuC pattern, stamped. Until
  then priced.

### P5. The consciousness reframing

- **CLAIM (as given):** the consciousness reframing - the habitat/bond reading
  (Fig 11: the harness as substituted habitat; Fig 12: bonds, arrangement, the two
  currencies) extended to frame consciousness-adjacent material operationally.
- **EVIDENCE:** the figures' own lines (Fig 11, Fig 12) and the corpus's
  parapsychology/consciousness-studies domain listing held as an instance row - the
  instances are banked; the REFRAME (the forall over the material) is not.
- **FALSIFIER (named, standing):** a reframe instance whose operational prediction
  contradicts a figures' verdict after re-census - recorded as a domain conflict per
  the WATSON authority order.
- **DEPENDENCY:** the same as P1 - the record's ruling channel, at scope, never in
  universal grammar. Priced permanently unless the arbiter pays.

---

## 4. THE PRICED COLUMN - THE SWEEP'S ADDITIONAL ROWS

The sweep over the record's headline prose (runs 858-882 + the target ledger): every
claim found that is neither kernel-paid nor in the user's five, CLASSIFIED here by the
discipline. This is the sweep's deliverable: classification applied, nothing silently
promoted.

### P6. The certified measure's reach beyond the emissions

- **CLAIM:** "the certified measures' coverage excludes the answer-lanes instances"
  GENERALIZED: mu_C (carrier-determined, certificate-blind) cannot reach the leaf at
  any scale.
- **STATUS:** PRICED. H9 holds the measurements at the 340 emissions; the general
  exclusion is Run 875's "STRUCTURAL, not incidental" reading - a reading over two
  lanes, not a receipt.
- **EVIDENCE:** Runs 874/875 (the rank-1 carries through both forms by construction).
- **FALSIFIER:** a carrier where comm_rank > 1 at some cut AND mu_C exceeds the
  trivial bound while staying size-bounded - the boundary's first counterinstance
  cell.
- **DEPENDENCY:** a size-bound theorem at the certificate lane (Run 875's named gap:
  "NO SIZE-BOUND THEOREM EXISTS AT THE CERTIFICATE LANE"; the convention question is
  the new registration's design object). Landing it = the payment.

### P7. The barrier-cleanliness certificate (the sweep's first RECLASSIFICATION)

- **CLAIM (as the record's prose currently reads):** "BARRIER-CLEAN:
  CONSTRUCTIVE-PLANTING, BARRIER-LEGAL - the Door 2 trust precondition is met."
- **CLASSIFICATION:** PRICED, not held. The audit is a document pass with
  pre-registered refuters honored at 5/5 - it is NOT a kernel receipt and no theorem's
  statement is "the route is barrier-clean". The record's own upgrade (Run 876b)
  already says this: the certificate is STANDING-AUDIT class, revocable.
- **EVIDENCE:** Run 876 (the five techniques classified; none natural: the exposure
  conjunction never forms; not relativizing, not algebrizing).
- **FALSIFIER (named, standing, from Run 876b):** the three tripwires - (a) a
  predicate widened to table-wide/dense-class scope; (b) a poly-time-at-scale packing
  search proven large on a dense class; (c) an L2-pack proof defect. ANY firing
  revokes the certificate and re-runs the audit.
- **DEPENDENCY:** the tripwires' standing quiet + the revocation protocol remaining
  attached. The wrap MUST carry the tripwire hedge with every "barrier-clean"
  sentence; unhedged "barrier-clean" is held-grammar projection and gets cut.
- **SWEEP NOTE:** this is the one row where the record's own grammar ("THE DOOR 2
  TRUST PRECONDITION IS MET", "certified") outruns the kernel-paid test. The ledger's
  classification governs the wrap, and the reclassification is recorded here.

### P8. The trap census is all-supply-side

- **CLAIM:** every landing to date in the witness-forward program is a SUPPLY landing;
  Trap A (both faces) and Trap C NEVER fired.
- **STATUS:** PRICED. It is a census over the attempts to date (Runs 865/872d/873b/
  881) - a summary over receipts, not itself a receipt.
- **EVIDENCE:** the per-attempt classifications, each receipt-backed (H5, H11, H12).
- **FALSIFIER:** Trap A or Trap C firing on the FIRST future attempt - the census
  sentence dies with its "to date".
- **DEPENDENCY:** none that promotes it (it is inherently an index of attempts to
  date); the wrap states it in priced grammar with the falsifier named, exactly as
  Run 881's FOR-Q31 paragraph already does ("a measured fact, not a reading" - about
  the census's inputs, which does not make the census a receipt).

### P9. The NP-lift is the rate-limiter

- **CLAIM (the target ledger's stated diagnosis):** none of the four Targets is the
  bottleneck anymore; the NP-lift itself is - the instrument has out-built its own
  premise layer.
- **STATUS:** PRICED. A diagnosis, not a receipt.
- **EVIDENCE:** Run 857 (the E-hardness scale-chain landed at all three windows via
  the geometry route; all four Targets at NAME + TOY ARTIFACT, none discharged, none
  the rate-limiter); the toy layer's completion (H5, H11).
- **FALSIFIER:** one of the four Targets re-opening as the limiter (a premise's toy
  artifact invalidated, or the E-side chain's discharge failing at a wider window), or
  the lift closing first (which would retire the sentence from the other side).
- **DEPENDENCY:** the supply line's payment (P3's dependency) - landing it makes the
  diagnosis obsolete rather than held; the wrap states it priced with that named.

### P10. No surfaced proof type carries certification across the Boolean seam

- **CLAIM:** the corpus's machinery does not carry certification across the Boolean
  seam at any scale we can test.
- **STATUS:** PRICED. A forall over surfaced items, held per-instance (the five
  refuted/not-imported verdicts are each receipt-backed), un-paid over the corpus.
- **EVIDENCE:** the target ledger section 2's verdict table (each verdict with its
  named fatal gap); the corpus verdicts Q2/Q5-Q9 (Kind-2 blocks named, the language
  extensions named and priced); the standing re-sweep on the watchables page (run 859)
  is the watch.
- **FALSIFIER:** the re-sweep surfacing a sound import whose crossing survives the
  record's import discipline - one item is enough to kill the sentence.
- **DEPENDENCY:** the re-sweep's own payment class: each new item's verdict stamped;
  the forall itself can only ever be priced (same shape as P1).

### P11. The growth law beyond the measured windows

- **CLAIM:** the witness side strengthens at all n (no polynomial plateau anywhere).
- **STATUS:** PRICED beyond the windows; the window-scoped version is HELD (see the
  sweep's hold, Section 6 row S5).
- **EVIDENCE:** the curve at five toy windows, three certified points, the LB cells
  floors, the n=16 cell censored (Run 859); basis-invariance under both registered
  measures (Run 869, R2 = 0.9585/0.975, every per-step factor >= 1.25, the polynomial
  discriminant's WRONG SIGN at both comparable LB cells).
- **FALSIFIER (pre-registered, standing, three of them - Runs 859/869):** the
  poly-residual <= 0; the doubling-decay < 1.2 at two fully-laddered windows; the
  ladder-stall. All quiet to date under BOTH measures.
- **DEPENDENCY:** each new window's landing per the pre-registered build order. The
  alarm structure stays attached to every wrap sentence about the curve.

### P12. N1's structural separation certificate

- **CLAIM:** the banked grep-verified separation (hypothesis-only definitions - the
  canary, the named-not-minted clauses, the Target pages' not-discharged statements,
  the parked statement-shapes - never reaching an unconditional headline conclusion)
  holds STRUCTURALLY, certified by the kernel's own environment rather than by grep.
- **STATUS:** PRICED PENDING. At draft time N1 is not banked on the record (the
  record's last entry is Run 882); the gate is imminent but a gate is not a payment.
- **EVIDENCE:** the N1 draft's own artifacts (the checker, the drivers, the graph
  JSONs, the throwaway self-check) + the prior case chain (Run 800's three-way
  must-fail check; Run 810's clause fill; Run 794's sweep).
- **FALSIFIER (named by N1 itself, standing):** the audit's stated LIMIT - a discharge
  that builds the canary's content without naming the target constants/shapes, or a
  discharge hidden behind a non-target-shaped hypothesis telescope; plus any firing
  of the production reachability report.
- **DEPENDENCY:** the N1 RUN entry stamped on the record by the main session with the
  axiom audit green. The wrap consumes N1 only after that stamp; before it, priced
  grammar ("pending, falsifier named").

### P13. The three gates themselves (N1 + the report + the supply numbers)

- **CLAIM:** the gates land within the hour.
- **STATUS:** PRICED PENDING at draft time. The draft is posed BEFORE Q31 fires, per
  the posing; the ledger treats the gates as unbanked arrivals. Q31's finalization
  consumes this draft WHEN they land - the consumption act is the payment event, and
  each landed gate re-enters this ledger as its own classified row (P12 for N1; the
  report and the supply numbers per the assignment rule at stamp time).
- **FALSIFIER:** a gate failing to land or landing with a firing refuter - the Q31
  finalization then proceeds on priced grammar only, which is exactly what this
  ledger makes safe.
- **DEPENDENCY:** the main session's stamps.

### P14. The supply line at scale

- **CLAIM:** the deficit's remedy exists at scale / the packing-feasibility scale law
  stays feasible at the declared demand.
- **STATUS:** PRICED. The toy numbers are held (H10); the scale sentence has no
  receipt.
- **EVIDENCE:** Runs 877/879b/879c/881/882 (the deficit's composition: the universe
  floor vanishes exactly at n=17 while the carrier shortfall grows by exactly 1 - the
  total n-stable; the supply curve FLAT at (16,9),(17,9); the deficit
  carrier-structural, class-wide, not design-choosable at the toy).
- **FALSIFIER (named, standing):** the empty-search landing (P3's falsifier, shared) -
  or its negation: a demand-side remedy landing (the sharp keying's walls-class
  opening, or a carrier class whose nu meets the declared demand at scale).
- **DEPENDENCY:** the packing-feasibility scale law's measurement at the next window
  + a remedy landing, per the attempt norm. Run 881's ledger line is the wrap's
  template: "the lift's residual is the supply line, unambiguous."

### P15. The K2 keying adjudication

- **CLAIM:** the nstar-keyed stability-singleton residual (the length-14 S3 flag
  under inherited keying) adjudicates clean under dual-keying.
- **STATUS:** PRICED. Named as v4's item (Run 881(b)); Q37 repaired the instance
  (H11) but the keying adjudication itself is not yet paid.
- **EVIDENCE:** Runs 873b (the singleton's anatomy, independently verified three
  ways), 872f (the class-is-path coin at the death cell), 881 (the residual named),
  882 (the repair restoring K2 at the lifted carrier).
- **FALSIFIER:** the adjudication's own pre-registered refuter at v4 (whichever
  keying test the registration freezes).
- **DEPENDENCY:** v4's registration frozen and its run stamped.

### P16. The strata handoff (OPEN AWAITING TAKER)

- **CLAIM:** the s=6-11 strata-build's independent replication (the recipe + the
  ground truth published; a taker's replication is the independent-replication watch).
- **STATUS:** PRICED. An awaited watcher - the record can hold the offer, not the
  replication.
- **EVIDENCE:** the record's standing row (the README status rows, Run 795-era): the
  recipe + ground truth published, the machine constraint stated, the dispute
  channels named.
- **FALSIFIER:** none standing (the watch IS the open state); the row's danger is the
  opposite - silent promotion by prose saying "handed off".
- **DEPENDENCY:** a taker's replication landing and being stamped. Priced until then;
  the wrap says OPEN AWAITING TAKER, verbatim.

### P17. The terminal receipt

- **CLAIM:** the Boolean question's ground-certified receipt - the record's terminal
  condition.
- **STATUS:** PRICED, and the wrap is FORBIDDEN from claiming it (Run 210 verbatim:
  "THE TERMINATION-CONDITION IS NOT MET"; Run 738's four-property decomposition;
  run 178's exclusion of algebraic-frame substitutes). This row exists so the wrap's
  grammar has a named slot for the boundary statement: the wrap states what IS paid
  (the held column), what is priced (this column), and that the terminal receipt is
  priced - which IS the honest boundary statement. NO P=NP OR P!=NP CLAIM.
- **EVIDENCE:** the held column, whole.
- **FALSIFIER:** n/a as standing falsifier - the row's content is the unfired
  termination condition itself; its named state is Run 738's 10-rung classification
  (the A-mechanical rungs closed; the b-rungs named; the c-rung PARKED, no instrument
  staged).
- **DEPENDENCY:** the A->Boolean crossing's instrument + the final audit - the
  record's own pricing, unchanged by this ledger.

---

## 5. THE PROMOTION MECHANISM

### 5.1 What counts as a ground-payment (per Run 738's ruling)

A ground-payment for a ledger row is a receipt satisfying ALL FOUR of Run 738's
record-mandated properties:

1. **The per-artifact receipt shape:** claim / SHA-256 / checker / command / result /
   status / scope / reverser (the record's lines 1814-1817 shape).
2. **Kernel-checking at the certified axiom norm:** [propext, Classical.choice,
   Quot.sound] or leaner, zero sorryAx, the per-theorem norm owned by the generated
   axiom audit. (For R-F and R-M rows: the frozen-registration/live-check or
   exact-doubly-computed discipline per the attempt norm, with the falsifiers
   pre-registered before the run.)
3. **The ground-decides rule (Fig 9:42, Fig 12:94):** the map terminates at
   SATURATION, never at the Boolean. A payment decides the row's CONTENT, never the
   P-vs-NP question; no payment reads as a P=NP or P!=NP claim.
4. **Arrival through the lineage:** the claim comes through the record's own
   chain - THE_FORMULA step 7's SEARCHED->INWARD->OUTWARD - with every premise
   discharged by a certified ordinary term. An import arrives as ADJACENT evidence
   (the priced column's evidence slot), never as the receipt itself.

Per the assignment rule: payment types (R-K), (R-F), (R-M) whose statement IS the
row's claim promote the row. Anything else feeds the evidence slot and the row
stays priced.

**The two channels, stated honestly:**

- **Channel (a), the kernel channel:** the Lean landing (or frozen-registration live
  check, or exact pinned measurement) + the stamp. Promotes to HELD at scope.
- **Channel (b), the ruling channel:** for the rows whose content is ontology,
  convention, or a forall over open domains (P1, P2, P5, P10, P16) - the arbiter
  banks an explicit RULING-class record entry with scope + falsifier named. This is a
  payment ON THE RECORD and it holds the row AS A RULING AT SCOPE. It does NOT
  convert the row's content into kernel-held grammar: a ruling is held in the
  record's ruling column, and the wrap's sentence about it keeps the "as ruled, at
  scope, falsifier named" hedge. (The record already has this machinery: 47 typed
  RULING/CORRECT/RETRACT/KILL/LAW rows.)

### 5.2 The promotion protocol (the steps, in order)

1. **Restate:** the priced claim is restated as a named statement whose content is
   exactly the row's claim, at the row's scope - named-not-minted: the statement is
   NAMED before anything mints behind it.
2. **Pay:** the landing (Lean / frozen-registration run / exact measurement) executes
   against the named statement, with the row's standing falsifier PRE-REGISTERED
   before the run.
3. **Audit:** the axiom audit runs green (per-theorem norm; the generated audit owns
   the claim); for standing-audit-class rows, the tripwires are checked quiet.
4. **Stamp:** the main session stamps the RUN entry on
   PvNP-Lean/record/TETHER_VPVNP_TRANSFER_RECORD.md with the receipt class named.
5. **Promote:** the ledger row moves to the held column citing the RUN, with the
   receipt's scope line carried verbatim; the priced column's row retires with a
   pointer. The subagent ledger (this file) is superseded by the record's stamp -
   the record is the arbiter of what has promoted.

### 5.3 Who certifies

- **The kernel is the arbiter** for channel (a) - not the drafting session, not the
  wrap's prose. The axiom audit and the environment's dependency audits (N1's class)
  are the kernel's own instruments.
- **The record's stamp is the certification act:** a RUN entry by the main session on
  the record, with the receipt class and scope. A receipt that exists nowhere on the
  record has not paid; a receipt on the record without the audit has not paid.
- **The audit is the standing check:** the generated honesty artifacts + the typed
  badges + the standing audits (Run 876b's tripwires; N1's dependency class; the
  INTEGRITY check Run 858 fixed and kept). Certification is not an event only - it
  stays revocable per its own falsifiers. The held column's rows carry their
  revocation machinery by reference to the record; the ledger does not duplicate it.

---

## 6. THE SWEEP LEDGER (every swept claim, classified)

| # | Claim found in the record's prose / target ledger | Classification | Note |
|---|---|---|---|
| S1 | Instrument certified (41 headlines) | HELD (H1) | receipt = Run 795. |
| S2 | mu_C theorems | HELD (H2) | scopes named in the statements themselves. |
| S3 | Covering lemma + verification scheme | HELD (H3, H6) | Run 874b. |
| S4 | Attempt 3 = 340/340 | HELD (H5) | frozen registration. |
| S5 | Growth law, witness side strengthens | HELD at the five windows, BOTH measures (H9-class measured receipts, Runs 859/869, measure-relative riders per the A6 clause); the all-n version PRICED (P11) | the sweep's cleanest scope split. |
| S6 | mu_C excludes the answer-lanes instances | HELD at the emissions (H9); the generalized exclusion PRICED (P6) | Run 875's "structural" is a reading over lanes, not a theorem at the certificate lane. |
| S7 | Supply numbers (m=9, d=8, class-wide, flat curve) | HELD at the gate keying / toy carrier / 18 arrangements (H10); the scale version PRICED (P14) | doubly computed, tau exhaustive. |
| S8 | Barrier-clean / constructive-planting | PRICED (P7) - RECLASSIFIED | the record's "certificate / trust precondition" grammar outruns the kernel-paid test; the wrap carries the tripwire hedge. |
| S9 | Trap census all-supply-side | PRICED (P8) | summary over receipts. |
| S10 | The NP-lift is the rate-limiter | PRICED (P9) | Run 857 is adjacent evidence. |
| S11 | No proof type crosses the seam | PRICED (P10) | per-instance held, forall priced. |
| S12 | N1's structural separation | PRICED PENDING (P12) | imminent gate, not yet a stamp. |
| S13 | The strata handoff | PRICED (P16) | OPEN AWAITING TAKER, verbatim. |
| S14 | The terminal receipt | PRICED (P17), forbidden to claim | Run 210/738. |
| S15 | The E-side premise no longer the bottleneck | PRICED, folded into P9 | same diagnosis, one row. |
| S16 | The Q37 repair verdict | HELD at the length-15 singleton (H11); "the lifts repair at scale" PRICED (folded into P14) | the frozen Phase-0 registration. |
| S17 | The class verdicts (NP-type-absorbed, not avoidance-shaped) | HELD at scope (H12) | the document-only pass over banked numbers; the falsifiers (the avoidance-shape refuter's three productions) stayed unfired and are named in the run. |
| S18 | INTEGRITY: OK | HELD (H14) | the root cause found, the check kept, the .lean never touched (git-verified). |
| S19 | "The filters remain filters; the kernel is the arbiter" | DISCIPLINE, not a claim row | it is this ledger's rule 0; nothing to promote. |
| S20 | The named-not-minted convention | DISCIPLINE, not a claim row | enforced by the assignment rule (restatement before payment). |
| S21 | The engineered sparse slice | HELD as the named term + the measured law at the matched cells (H13); the generic-hardness reading PRICED (folded into P11's falsifier structure) | Run 878's first-use rule: cite Run 876 + Run 872e on first use. |

Sweep verdict: no silent promotions. One reclassification with grammar force (S8/P7);
everything else lands in the two columns with its scope carried.

---

## 7. WHAT Q31'S FINALIZATION CONSUMES

1. The assignment rule (Section 1) - the wrap's sentence-level grammar test.
2. The held column (Section 2) - assertable plainly WITH scope lines.
3. The priced column (Sections 3-4) - every sentence carries evidence + falsifier +
   dependency or gets cut; P12/P13 resolve at stamp time (the gates' landing converts
   them in place, via Section 5's protocol, not by prose).
4. The promotion mechanism (Section 5) - the wrap cites it wherever the wrap says
   "this row would promote if ...".
5. The sweep (Section 6) - the classification table the wrap's own claims must not
   contradict; P7's tripwire hedge is MANDATORY wherever the wrap says
   "barrier-clean".

The wrap's boundary statement, in the ledger's own grammar: the held column is what
the kernel has paid; the priced column is everything else, with its settlement terms
written on it; the terminal receipt is priced and stays priced; NO P=NP OR P!=NP
CLAIM. Circle.
