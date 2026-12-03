# C1 - THE CORRECTED INVARIANT CHAIN: the consolidation paper-form (run 428)
## the session's mathematical content as ONE document: the refutation, the corrected invariant, the step, the conditional closure, the Route B scaffold, the three kernel-refutations, the bridge's rungs, and the honest open map

**Provenance:** Block5.lean's refutation (run 399: `trackInv_ge_one_false`); Subagent H's
step paper-form (`trackinvc_step_paper_form.md`, run 405); Subagent J's Block5c.lean (run
409); Subagent M's Block5d.lean (run 416); Subagent L's Bridge.lean (run 419); the BR3
pricing (`bridge_br3_ac0_rung_paper_form.md`, run 421); Subagent K's Block2 section-6 (run
422); Subagent O's Block5e.lean (run 425); Subagent BR3-a's BridgeAc0.lean + Subagent N's
ReceiptA3.lean (run 427). This document consolidates the session's landings into one chain;
each constituent keeps its own paper-form as the deeper source.
**TOY-INVARIANT AND FILTER WORK ONLY: this is the toy encoding's certificate algebra
(satOfBits / dnfVal / termSat / Lit / covers over fixed-width Bool lists) plus the
FILTERS-level ladder plans over it. It is NOT a complexity claim. There is NO P = NP and NO
P != NP claim of any kind here or downstream. Every model, frame, schema, measure and
conjecture below is a FILTER - an instrument for reading the receipts, the sweep and the
harnesses, never a claim about SAT or circuits. A rung that fails is a banked negative.**

---

## 1. THE CORRECTED INVARIANT CHAIN

### 1.1 The kernel-refutation of TrackInv (run 399)

The banked loop-closure target `trackInv_all : forall s, TrackInv s` is FALSE AS STATED,
with the kernel-checked proof of the negation (`trackInv_ge_one_false`,
`not_trackInv_all`). The mechanism: for every s >= 1, TrackInv's all-SAT clause forces every
certificate point to satisfy `satOfBits a = true`; the 1-term all-any DNF
`List.replicate n Lit.any` (padded with s-1 empty terms) evaluates TRUE on every uniform
point (`termSat_allAny` + `dnfVal_of_term_true`), so the resistance clause
"every s-term DNF errs on some certificate point" fails - the all-SAT clause and the
resistance clause are JOINTLY INCONSISTENT at s >= 1. The receipts never had that shape:
Receipt8 / `receipt_general` use MIXED ON/OFF anticheckers (A8 contains the FALSE point
`bitsOf 8 0`), with resistance semantics "every pattern errs on SOME point of the set";
erring on an OFF point is exactly what resists all-any. Block5 keeps the falsified statement
as an annotated FALSE MARKER: nothing downstream may consume it.

### 1.2 TrackInvC, the corrected form (proven at rungs 0 and 1)

Dropping the all-SAT clause gives the corrected invariant, on the same vocabulary:

```
TrackInvC s := exists n cert,
  (uniform: every a in cert has length n) /\ MutuallySep cert /\
  (resistance: every terms-list with terms.length = s errs on some a in cert,
   i.e. dnfVal terms a <> satOfBits a)
```

Proven floors, both base conventions:

- **Rung 0:** `trackInv_zero` (TrackInv 0: the '1000' singleton vs the empty DNF, which
  evaluates FALSE, so any SAT point resists) and `trackInvC_zero` (TrackInvC 0: the
  singleton ON certificate ['0100'] at n = 4, banked honestly in Block5d - no TrackInvC 0
  existed anywhere before);
- **Rung 1:** `trackInvC_one : TrackInvC 1`, FULLY PROVEN via Solution.lean's
  kernel-proven `receipt_general` (the canonical 3-point antichecker `A3set(k)`, the
  length-mismatch route `termSat_len_ne`).

The open work is THE STEP: rung s to rung s+1, for all s (section 1.3-1.5).

### 1.3 The step's structural half (Block5c, run 409)

Block5c.lean compiles exit 0 (501 lines, ONE sorry = the selection argument, axiom-audited).
The wiring splits exactly:

- **(a) Separation - DONE, kernel-checked.** `offSeparated_of_ne` derives the entering
  point's OFF-separation from mere `p <> b` (distinct Bool-lists differ at some index);
  `sep_extend_last` lifts it across the append; uniformity rides `hplen: p.length = n`.
- **(b) The resistance transfer - CLOSED OUTRIGHT.** `errsSet` (E(rest), both membership
  directions), `errsSet_nonempty` (the resistance clause restated pointwise), the
  constructive dichotomy `defeats_or_witness`, then `resistsC_extend` -> `certInvC_extend`
  -> `trackInvC_step`: the rung-s clause + the (F)-pair misclassification of p imply the
  rung-(s+1) clause for `cert ++ [p]`, concluding the ACTUAL `TrackInvC (s+1)`.
- **The condition-F biconditional, EXACT:** `defPairF_coversE` +
  `coversE_defeats_of_noOver` + `defeats_cons_iff`. The glosses: the no-over-coverage on
  FALSE points; no unrepairable OFF-err left in E(rest). Writing the (s+1)-term DNF as
  `t :: rest`, the pair (rest, t) defeats cert iff `termSat t a = satOfBits a` for every
  `a in E(rest)` - t label-covers rest's errs-set.
- **The batch re-cut, STATED AND WIRED** (no silent one-point assumption; the data's A-set
  grows by MORE than one point per rung): `BatchNew`, `mutuallySep_append_batch`,
  `certInvC_extend_batch`, `trackInvC_step_batch`.
- **Route B's data predicates** (FILTERS, no proof obligations, falsifier-keyed F3/F4):
  `IsTowerPoint`, `TowerSkeleton`, `OffBallBand` (the 0.77-0.80 band), `TowerBallShape`,
  `BallAdj`, `TowerEnters`.
- **THE ONE REMAINING OBLIGATION (the sorry, precisely named):**
  `trackInvC_step_exists` - the SELECTION argument: given `CertInvC s n cert`, exhibit p
  with `p not-in cert`, `p.length = n`, misclassifying every (F)-pair. Nothing banked
  carries it: `errsSet_nonempty` is strictly weaker (E(rest) nonempty only), and no clause
  of the old invariant or `ExtConcls` sees E(rest).

### 1.4 The conditional forall-s closure (Block5d, run 416)

Block5d.lean compiles exit 0 (275 lines, ZERO real sorries; axiom profile
propext/Quot.sound/Classical.choice only, no sorryAx):

- **`B5D.SelC`** - the verbatim forall-closure of `trackInvC_step_exists`'s conclusion
  (freshness + length + the misclassification of EVERY (F)-pair), with TWO PINS:
  `selC_iff_step_exists_all` (SelC <-> the forall-closure of the named sorry's statement:
  no more, no less) and `trackInvC_step_exists_of_sel` (the one-line plug-in per instance);
- **The induction:** `trackInvC_all_conditional : SelC -> forall s, TrackInvC s` - the
  Nat.rec from 0, the step EXACTLY ONE LINE (obtain (n, cert) via `trackInvC_iff_body.mp`,
  apply hsel, apply `trackInvC_step`); plus `trackInvC_all_from_one_conditional` (the
  from-1 variant - BOTH base conventions plug in);
- **NO FAKED WITNESS:** the conditionality lives in SelC, stated precisely;
- **The batch variant banked as the primary-parallel:** `SelCBatch` +
  `trackInvC_all_batch_conditional`, with the honesty wrinkle pinned: the batch selection
  is NOT reducible to the one-point selection (the erring batch point may vary with the
  (F)-pair) - BUT THE CONVERSE IS PROVEN (`selCBatch_of_selC`: the singleton batch
  satisfies BatchNew - internal separation vacuous, cross-separation via
  `offSeparated_of_ne`).

### 1.5 The Route B scaffold (Block5e, run 425)

Block5e.lean compiles exit 0 (459 lines; the THREE intended sorries are D1/D2/D3, the named
structural helpers). The reduction: IF the sweep's data confirms the tower + OFF-ball shape
(`TowerBallShape`) and the entering point is an OFF point from the ball adjacent to the
tower's new tip (`TowerEnters`), THEN the selection reduces to per-instance misclassification.

- **The provable halves, kernel-clean:** freshness + length are direct conjuncts of
  `TowerEnters`; the OFF-side reorientation (`satOfBits p = false` turns the target into
  "the pair says TRUE on p"); **the radius data are FREE - no empirical input**
  (`ball_radius_pos` + `ball_tail_diff`: freshness + head agreement + equal lengths force
  `2 * k < n` and exhibit the tail position - a derivability surprise, banked).
- **THE TRANSFER ENGINE:** `termSat_congr` (a full-width term firing on the ON tip fires on
  any point agreeing at every fixed-literal index) -> `dnfVal_congr_ball` (a full-width
  HEAD-LOCKED term-list saying TRUE on the ON tip says TRUE on every ball point - notably
  the tower's alternation is NOT consumed, only `BallAdj` + the tip's ON-ness) ->
  `misclass_of_headLocked` (the (F)-pair => says TRUE on the tip => head-lock carries it to
  p => the err); `headLocked_of_covering` (the packing-form -> the head-lock form);
  `towerEnters_batch` (the singleton batch, kernel-clean).
- **The deliverable:** `towerEnters_selC` matching `trackInvC_step`'s hF VERBATIM +
  `towerEnters_step` (concluding the ACTUAL `TrackInvC (s+1)`) + `step_exists_of_towerEnters`
  - ALL conditional ONLY on D1+D2 (or D3).
- **The three named helpers, each consuming ONE precise sweep datum:**
  - **D1** `tail_headLocked_of_shape`: the old s-term tail pins no literal at position
    >= 2k (falsifier: one WITNESS row whose tail term pins a tail literal);
  - **D2** `repair_headLocked_of_shape`: the repairing term is head-locked (the
    isodiametric half: a tail-pinned repair cube splits the ball);
  - **D3** `ball_radius_covering`: the union, packing form - every (F)-pair term is
    `Lit.any` beyond the tower head.
- **The step-2 attack's shape, fully scaffolded:** the sweep's rows land -> D1/D2's datum
  checked -> the helpers proved or refuted -> `towerEnters_selC` -> SelC -> ONE LINE to
  `trackInvC_all_conditional`.

## 2. THE THREE KERNEL-REFUTATIONS (the session's honesty ledger)

The kernel-checks refuted THREE banked statements this session - each one was the map
correcting itself before the downstream consumed it.

- **(i) TrackInv's all-SAT clause (run 399).** Refuted: the all-SAT clause and the
  resistance clause are jointly inconsistent at s >= 1 (the all-any term, section 1.1).
  Machine-checked form: `trackInv_ge_one_false` + `not_trackInv_all` (Block5). Repair:
  TrackInvC (the all-SAT clause dropped, the mixed ON/OFF semantics the receipts actually
  have), proven at 0 and 1; the falsified statement retained as an annotated FALSE MARKER.
- **(ii) B2's collision-only CS (run 411).** Refuted: `stall_failure_explained` AS WRITTEN
  - the kernel-checked counterexample (`stall_failure_refuted`, Block2 line 771): n = 4,
  cap = 2, s = 2, M = 5 (2*5 = 2*(2*2+1), the fractional rung holds), p = 0000 fresh, the
  support 1000:2 + 0011:1 + 0101:1 + 0110:1 - ALL hypotheses hold (hfeas, hfrac, hp, hwell,
  hcol, htight) YET stallCond FAILS: demote 1000 (the budget D = 2), promote each escape by
  1 (P = 3) - all four clauses pass, the extended dual is feasible with mass M + 2. THE
  BLOCKER: `htight` carries complementary slackness ONLY ON COLLISION CUBES - a support
  point whose admissible cubes ALL carry slack promotes for free; the pairwise
  OFF-separation keeps the promotions unshared; D = 2 < P = 3. THE MISSING PREMISE: FULL CS
  (every support point carries a tight admissible cube) - exactly the docstring's escape
  structure (ii), the slack-promotion escape. Machine-checked form: `stall_failure_refuted`
  + section-5's fully-proven vocabulary (LitBetween, termSat_inter, loadW_ce, ceFeasible /
  ceWellFormed / ceTight / ceStallNeg). THE REPAIR (run 422, Subagent K):
  `stall_failure_explained_fullCS` - the theorem now carries `hfullCS`, the budget argument
  (each tight cube's promotions STRICTLY paid: `tight_cube_budget_cov` /
  `tight_cube_budget_nocov`; `loadW_adjust_parts`; `demotedLoadOn_ge` /
  `promotedLoadOn_ge`; `wsum_adjust_parts`; `certificate_mass_net`; omega against the
  witness's D <= P clause) - and the EXCLUSION CHECK `ceNoFullCS`: the section-5 falsifier
  instance does NOT satisfy hfullCS (Z1 = 0011 owns no tight admissible cube), so the
  repair genuinely excludes the machine-checked falsifier. Corollary: the docstring's
  `stall_from_no_full_gain` route is unsound as a reduction FROM THESE HYPOTHESES (the
  all-feasible mass bound is false even under full CS - the falsifier instance admits mass
  7 > 5); the witness is refuted DIRECTLY; the budget route does not consume hfrac
  (flagged honestly - the parity belongs to the LP-duality extraction).
- **(iii) ResistsC (A3set k) 2 false forall k (run 427).** Refuted: the 2-term DNF of the
  two exact ON-point cubes (the banked s2wall pair shape *1****** / 1******* at width
  k+4) is correct on all three canonical points, FOR EVERY k. Machine-checked form:
  ReceiptA3.lean (155 lines, zero sorries, exit 0). THE COHERENCE: the refutation MATCHES
  BR3-a's forcing corollary exactly - resistance at rung s requires onCount > s
  (`certInvAC0_m1_forces_onCount`); A3set has 2 ON points, so rung-2 resistance is
  impossible; the s2wall pair was already banked as the toy's own wall (Solution.lean).
  THE RE-PRICING: BR3-b as priced (consuming `ResistsC A3set 2`) is DEAD-ON-ARRIVAL - the
  priced receipt does not exist; the transport's consumed receipts are THE BANKED S0
  RECEIPTS (receipt_rung2: A5 at n = 8 resists every 2-term DNF, onCount 3 > 2; Rung5's),
  and the transport needs BR3-a's R2 first (the truth-table middle gates, section 3).

## 3. THE BRIDGE'S RUNGS

- **BR1 (the toy lift, BANKED).** `ReceiptGeneral`: for every k and every pattern p with
  `p.length = k + 4`, there is `a in A3set k` with `termSat p a <> satOfBits a` -
  kernel-proven at EVERY width by case analysis, no enumeration. Rung one of the ladder
  never waited for the step.
- **BR2 (the S0 -> S1 transport, BANKED, run 419).** Bridge.lean compiles exit 0, zero
  sorries, every theorem a transport of banked material. (1) The size measure:
  `dnfSize = terms.length` (the S1 definition verbatim; `size_measures_match` by rfl).
  (2) The class match is an IFF with NO slack constant: `s0_s1_class_iff` (the encoding is
  the identity on the data) - plus ONE precisely named REAL SLACK: the S0 quantifier admits
  off-width terms; they are INERT (`termSat_offwidth_inert`, `dnfVal_eq_live`) and are
  exactly the constant-false junk DNF, which has NO s-size circuit image (every full-width
  term fires on its own cube); the two ends pinned (`resistsC_onPoint`: an S0-resisting
  cert always carries an ON point; `resistsCirc_offPoint`: an S1-resisting cert always
  carries an OFF point). (3) THE EVALUATION EQUIVALENCE UNCONDITIONAL: `termEvalC t a =
  termSat t a` and `evalDNFC terms a = dnfVal terms a` for EVERY term list and input, no
  side condition. (4) The headline `bridge_BR2_rung1`: for every k, every 1-size DNF-
  circuit over width-(k+4) patterns errs on one of the three canonical points - THE WIDTH
  UNBOUNDED. (5) The packaging: `ResistsCirc` / `CertInvCirc` / `TrackInvCirc` (the
  G_S1^win(s) schema verbatim), `trackInvCirc_one` transports the banked base. NOT claimed:
  the window -> uniform-n lift and s > 1 (the S0 frontier).
- **BR3-a (the AC0/S2 schema's first session, BANKED, run 427).** BridgeAc0.lean exit 0,
  zero sorries. (1) The encoding `Ac0Circ3`: bottom literal gates (positional reading,
  polarity = the Lit), middle AND-gates over arbitrary literal lists, top OR - width-free
  by construction, the wire-inert junk padding alive on the attacking side
  (`evalAC0_eq_dnfVal_fullwidth`). (2) The TWO MEASURES pinned: `m1Size` (the S1 measure
  re-used) and `ac0Size` = 1 + the middle-gate count (the GATE-COUNT DEFAULT); the schema
  carries the measure as an explicit parameter. (3) The support-w fragment
  (`midSupport_eq_termWidth`). (4) THE M1-KILL EXACT: `defeats_by_pointTerms` +
  `ac0_m1_dead` - at `onCount <= s` the point-term construction (one full-width term per ON
  point, padded with wire-inert junk) is a depth-3 circuit CORRECT ON THE WHOLE
  CERTIFICATE, so resistance is provably FALSE (general over the all-OFF case). (5) THE
  FORCING COROLLARIES: `certInvAC0_m1_forces_onCount` - an M1-resisting cert has MORE than
  s ON points; THE TOWER SHAPE IS FORCED BY THE KILL, consistent with the banked data
  (A3set's 2 ON points vs its certified s = 2 wall). (6) The measure-parameterized schema
  `ResistsAC0` / `CertInvAC0` / `TrackInvAC0` verbatim + the embedding transports + the
  M1=>S0/S1 resistance transports. THE FIVE NAMED REMAINDERS (R1-R5): the exact-fan-in
  padding gap (F-BR3-1's live half: the kill does not fire at s < onCount - the window
  where the tower families sit), the richer middle layer (R2: OR-AND-OR not expressible in
  the current encoding), the wire->typed normalization (R3), the converse transports (R4),
  the depth-3 condition-F analogue (R5, BR3-d material).
- **BR3-b IN FLIGHT (run 427 spawn).** The rich encoding FIRST (R2: a support-w middle gate
  as an arbitrary w-wire function = the 2^w-term truth-table DNF), then the EXACT
  flattening (`evalAC0 C = dnfVal (flatten C)`, `|flatten C| <= s * 2^w`), then the
  transport over the BANKED receipts at the blown-up sizes (receipt_rung2's A5: the n = 8
  5-point set resisting every 2-term DNF, onCount 3 > 2). The transport consumes, never
  produces, the DNF receipts.
- **THE BR3 PRICING'S FINDINGS (run 421, the honest corrections).** (1) The S1-measure is
  PROVABLY DEAD at S2: under a top-fan-in-only measure, S2 = ALL Boolean functions at
  s >= 1 (the point-term DNF reads as a 1-top-fan-in depth-3 circuit), so G_S2^win(s) is
  FALSE at every width - the M1-kill is itself BR3's first bankable object. (2) The
  GATE-COUNT measure is honest: OR-OR-AND flattens one term per bottom gate (adds nothing
  beyond the budget), but OR-AND-OR flattens at up to w^m per middle gate (exponential) -
  the gap is real and large exactly there. (3) The SUPPORT-W FRAGMENT's exact price:
  s * 2^w (a middle gate of support w is an arbitrary w-wire function, hence a 2^w-term
  truth-table DNF); the word "approximated" is DISALLOWED - the resistance clause is
  worst-case pointwise, so only EXACT flattening transports. (4) The minimal widening
  exhibit: XOR on 2 wires is ONE support-2 middle gate and no 1-term DNF computes it.

## 4. THE OPEN ITEMS (the honest map)

- **The Farkas certificate (step 1's last lemma, K2 in flight).**
  `stall_dual_certificate_exists`: a weighted family of tight admissible cubes with
  promoted >= 1, demoted <= 1, and >= 1 unit on a p-covering cube. THE OBSTRUCTION: the
  naive one-tight-cube-per-point sum fails on the demotion side at the TIGHT-CUBE-OVERLAP
  MULTIPLICITY (a demoted point in two promoted points' tight cubes counts twice); K's
  counterexample attempts all died on the hfeas/htight walls; the certificate is CONJECTURED
  derivable via the consumption-matched form or the augmenting/reweighting argument on the
  tight-cube hypergraph - the parity hfrac enters HERE.
- **The selection argument (step 2's selection half).** `trackInvC_step_exists` (the named
  sorry) + the conditional closure around it (SelC, section 1.4) + the Route B scaffold
  (section 1.5) with the D1/D2/D3 data each keyed to its empirical datum. The instrument
  gap noted: the WITNESS rows' cover TERMS are not printed by the orchestrator (only the
  supports + nu*) - the D1/D2 checks need the D-checker or a covers-printing extension.
- **The falsifiers, ARMED.** (1) F1-F6 (the trackinvc paper-form's set: the COLLAPSE row,
  the nu* plateau/regress, the OFF-ball's 0.77-0.80 band, the ON +2-jumps, the s_ref drift,
  the support-count stall) - `falsifier_watch.py` machine-checks them against the sweep's
  JSONL per row, exit 1 on any fire (F2/F5 firing first means re-instrument, not
  re-theorize). (2) F-BR3-1..4 (the BR3 pricing's set: the M1-kill's formalization gap,
  the flattening-constant contradiction, the `ResistsC A3set 2` datum - now RESOLVED by
  refutation (iii) -, the H-TRANS falsifier at depth 3). (3) The D-checker's verdicts
  INCOMING: `d_checker.py` checks the tail-literal placement datum DIRECTLY at the toy
  windows (n = 8/10/12, s = 2..4): the tower-head extracted from the actual A-set (the ON
  points' longest common alternating prefix -> k), each cover term's pinned literals
  classified (head < 2k vs tail >= 2k), the per-(n,s) D1/D2/D3 verdicts + the JSON bank.
- **The gating map:** step 2's attack waits on the sweep's rows (the falsifier watch
  decides: the selection attack on all-clear, or the rung-limit datum on a fire); BR3-c/d
  wait on BR3-b's landing + the falsifiers; the tau_lit law reformulation waits on the
  s = 20-24 rows; step 5 waits on step 4. A failed item is a BANKED NEGATIVE: the rung,
  the datum, the falsifier that fired, recorded here and in the record.

*The circle is unchanged. Toy-invariant and filter work only - no P vs NP claim anywhere,
and every model, frame, schema, measure and conjecture above is a FILTER on the receipts,
the sweep and the harnesses, not a claim about SAT or circuits.*
