# TRACK-A: THE ANTICHECKER CONSTRUCTION'S CONTINUATION - THE CORRIDOR'S SAT_n PREDICATE LANDED IN LEAN, THE WD-L1 CONSUMPTION ROW FIRED, THE SHARPENED-FLOOR PROBE AT 12/14 EXCEEDED (Run 1178's consumption row's gate, Run 1175's unprobed face)

Date: 2026-12-11. One subagent pass, the demand lane's formal path. New files only:
LeanReceipts/LeanReceipts/WDConsumption.lean (the consumption module), scripts/track_a_bytegate.py,
scripts/track_a_floor_probe.py, this document, track_a_out.json. Logs: Temp\opencode\track_a_prereg_20261211.log,
track_a_bytegate_20261211.log, track_a_lean_build1..9_20261211.log (9 lake invocations), track_a_floorprobe_20261211.log,
track_a_probe_classical*.lean (5 probes), track_a_bytegate_lean_dump.txt, track_a_bytegate_out.json,
track_a_floorprobe_out.json. TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps). No existing
watson_*/posts file edited. No existing .lean file edited outside the new module (Statement.lean, Solution.lean, WDL1.lean
consumed read-only, byte-compatibly).

Mode: **grounded** (A7). The banked rows settle the targets and the readings; the Lean kernel is the arbiter for the
formal faces (the audit below is the kernel's own output, quoted from build 9's log); the byte gate is the anchor for
the predicate's identity face; the banked parse is the ground for WD-C1. Nothing in this pass scores itself.

## 0. THE QUESTION (one, well-formed)

LAND THE CORRIDOR'S SAT_n PREDICATE IN LEAN [the consumption row's gate, Run 1178's honest residue] - then the WD-L1
consumption row fires [the per-row certificates instantiated against the corridor's predicate] - then the
sharpened-floor probe at 12/14 [WD-1's remaining fire].

Effect terms: the answer decides whether the demand K-packing certificate's binding face moves from kernel-checked
clause (Run 1178, at the toy vocabulary) to kernel-checked clause CONSUMED AT CORRIDOR ROWS (the per-row certificates
kernel-instantiated against the corridor's own predicate), and whether the floor rows 12/14 sharpen. Cost of a wrong
reading: a consumption row against the wrong predicate would quietly re-price the certificate's binding (the object
collapse's face, FWD-3's class). Undoable: the module is one new file, rebuildable.

## 1. SEARCHED (A3, first)

- The Lean lane's state: 0 lean/lake processes running; WD-L1's OLEAN stamped 12/11 7:36 AM (WD-L1's session has
  exited). THE LANE FREE. This pass occupied slot 1; all builds serial; the max-4 cap respected (never more than 1
  concurrent).
- THE DISCOVERY THAT SHAPED STEP-1: the corridor's SAT_n predicate ALREADY EXISTS in Lean. Statement.lean's header,
  verbatim: "The toy SAT_n encoding from the tether record (runs 177/180): Encoding: FALSE = [F,F], a = [F,T,F],
  b = [F,T,T], NOT E = [T,F] ++ E, AND E F = [T,T,F] ++ E ++ F, OR E F = [T,T,T] ++ E ++ F (prefix-free). A bit string
  decodes to the first complete formula that is a prefix of it; failed decodes label the input not-satisfiable." Run
  1094's verified encoding (record :23494), verbatim: "a length-n string is in SAT_n iff its decoded prefix formula
  (unique, prefix-free) is satisfiable; failed decodes label 0 - the encoding FALSE = 00, a = 010, b = 011,
  NOT = 10-E, AND = 110-EE, OR = 111-EE, satisfiability over the four 2-bit assignments, trailing bits padding". The
  two texts MATCH token-for-token.
- THE CONFLICT NAMED: the Run 1178 honest residue (watson_wdl1_lean.md section 4, item 3) asserts the per-row
  certificates' predicate is "the corridor's SAT_n (the run177 encoding), not the toy `satOfBits` this module's
  dnfVal machinery rides on". Statement.lean's own header asserts satOfBits IS the run177/180 encoding. Two banked
  authorities disagree at the predicate's identity face. THE DISCIPLINE: settled by BYTE-VERIFICATION, not by reading
  either authority (Fig 2 :29-30). The byte gate IS STEP-1.
- The consumption row's gated form, verbatim (Run 1178's honest residue): "The exhibited certificates of Run 1175 are
  NOT instantiated in Lean: their truth tables are the corridor's SAT_n (the run177 encoding), not the toy
  `satOfBits` this module's dnfVal machinery rides on; instantiating them against the wrong predicate would be the
  object collapse (FWD-3's class). The clause is formalized; the per-row instances stay Python-side receipts, per the
  module's own scope header."
- The consumption row's named form (Run 1178's ROW WDL1-3, verbatim): "OPTIONAL, the main session's office: a Lean
  consumption row - instantiating wdl1_pairs at a corridor width would need the corridor's SAT_n predicate landed in
  Lean (a priced extension, never fired here)."
- The sharpened-floor probe's named form (Run 1175, section 5, verbatim): "at the floor rows 12/14 the max may sit
  above 28/33, and a sharpened-floor probe (does the packing exceed the floor?) is the priced follow-on, NOT fired
  here."
- The banked certificates: p5_reach_out.json cert_X / cert_pairs per row (MSB-first bit indices; Statement.lean's
  bitsOf is MSB-first, the same convention). The exactness faces: dnf7 + receipt7 and dnf10 + receipt10 already
  kernel-proven in Solution.lean; check8full defined in Statement.lean, NOT yet proven (decided fresh here).
- SEARCHED verdict: no prior module instantiates the Run 1175 certificates in Lean, and no prior row probes the
  packing above the floors. The absence is a banked SEARCHED result, not a proof of absence (Fig 8 :39).

## 2. THE PRE-REGISTRATION (C2, frozen BEFORE any build)

Frozen verbatim in track_a_prereg_20261211.log before the first build. The sequence's steps stated first:

- **STEP-1**: the corridor's SAT_n predicate in Lean: the predicate's exact Lean face named (satOfBits,
  Statement.lean, read-only consumption); the byte gate: route A (run177_toy_witness.py's parse_prefix +
  satisfiable exec'd verbatim), route B (wf_v3_attempt.ftab_for), route C (Lean satOfBits (bitsOf n v) over all 2^n
  strings at n = 6, 7, 8, 10 via a lake env lean eval dump); all three byte-equal or F-A-1 fires.
- **STEP-2**: the consumption row: a NEW module instantiating WDL1Cert at rows 7/8/10 from the banked Run 1175
  certificates, every clause closed by decide in the kernel; the lower faces (wdl1_lower, wdl1_minDNF_ge); the
  demand faces (wdl1_demand) with the banked exact minimum s = k per row, concluding 2*k - 1 <= demandRow s, i.e.
  the demand rows 5 / 11 / 25 kernel-certified end-to-end.
- **STEP-3**: the sharpened-floor probe at 12/14: does the max integral packing exceed 28 / 33? Escalation declared:
  greedy V1/V2/V3 without early stop below target+1, V4 128 restarts (seed 1171), the exact decision search (node
  budget 2e6, deadline 600 s per row).

The falsifiers, stated FIRST: [F-A-1] the predicate's form mismatches the corridor's encoding (the consumption row
REFUSED at the predicate face); [F-A-2] the consumption row's certificates don't instantiate (the type mismatch
named); [F-A-3] the sharpened-floor probe's reach falls short (the grade drops to cheap-but-weak at those rows).
Acceptance per step frozen: STEP-1 iff the three-route gate is GREEN with banked digests; STEP-2 iff 0 errors on the
pinned toolchain, the OLEAN exists, the audit at [propext, Quot.sound] or cleaner, NO sorryAx, NO Classical.choice
introduced by this module, and the demand rows come out as kernel theorems; STEP-3 per the frozen reading rules
(EXCEEDS only with a WD-C1-verified certificate; TIGHT-PROVEN only by a COMPLETED search; UNPROBED on budget
exhaustion, never silently short).

## 3. THE BUILD (each step landed before the next fired)

### STEP-1: THE BYTE GATE (LANDED)

Three routes at n = 6, 7, 8, 10, canonical form one char per input integer (MSB-first, the run177 order), SHA256 per
width. THE GATE IS GREEN, THREE-WAY IDENTICAL per width:

| n | one-points (census gate) | SHA256 (A = B = C) |
|---|---|---|
| 6 | 24 | 990b29bfd36c110ac9e8f68371a32344486f97340ac4ffd61c0a5e94e58f4ab9 |
| 7 | 50 | 6da7a9e06de8322ce58c54bfdf5a6c57fde5a30c9695bb88bcf4a37086c82ef1 |
| 8 | 105 | 8d0dd8b1d85b4f9be0bec6f48b43828db9979252f7d15418ea22e7ded49b7b2f |
| 10 | 468 | 73b65a94235dcc16af0e543aa8f7705ea61a5e5c5f8a2e43959c4f025f2053b1 |

THE DELTA FROM dnfVal'S DECODE LANGUAGE, named: dnfVal evaluates a DNF (a list of List Lit) on a string; the
corridor's SAT_n is decode-then-satisfy: a prefix-free parse of the string into a Form, then satisfiability over the
four 2-bit assignments, failed decodes = 0, trailing bits padding. The consumption row uses satOfBits as f and
dnfVal only inside the exactness hypothesis hrep (where it is the right vocabulary: a DNF's classification).

**THE CORRECTION BANKED (the refutation of this pass's own starting authority):** the Run 1178 residue's premise
("not the toy satOfBits") is REFUTED at the predicate face by the byte gate: satOfBits IS the corridor's SAT_n. The
predicate was never the missing face; the missing face was the instantiation only. F-A-1 NOT fired.

### STEP-2: THE CONSUMPTION ROW (LANDED)

Module LeanReceipts/LeanReceipts/WDConsumption.lean, built with lake +leanprover/lean4:v4.36.0 (the lockstep pin on
every invocation; maxHeartbeats 100000000 + maxRecDepth 5000000; the file UTF-8, BOM-stripped, verified byte-level:
69 6D 70 = "imp"). 9 lake invocations, every error named and fixed: build 1 (13 errors: valOf's foldl route,
simp-step overruns, Nat.dvd_pow_self and List.map_ext absent from the import closure, Bool.beq_iff_eq absent,
decidable_of_decidable_of_iff's argument direction, the pair table's p.2 projection arity); build 2 (5); build 3
(5); build 4 (1: the congrArg level at the divmod identity); build 5 (1: the numeral-in-Bool type error); build 6
(**0 errors, but the audit showed Classical.choice in the profiles**); builds 7-8 (the Classical source hunt by
probe: beq_mpr's simp_all carries Classical.choice - replaced by Bool.noConfusion; core Nat.mod_mul_right_div_self
carries Classical.choice in its own proof - REFUSED on audit grounds, the identity re-derived choice-free in-module
via a div_add_mod decomposition + a mod2_peel lemma; two more choice-free fixes: valOf_lt and bitsOf_valOf's full
simps replaced by explicit steps); build 9 (**LANDED, 0 errors, the audit fully clean**).

The certificate instances (the banked Run 1175 certificates, every clause closed by decide in the kernel against
satOfBits):

| row | k | demand row | certificate | witness selector | exactness face | demand face |
|---|---|---|---|---|---|---|
| 7 | 3 | 5 | row7_cert | pairZ 7 Ws7 (3 pairs) | sterms7_exact (dnf7, receipt7) | row7_demand: 2*3-1 <= demandRow 3 |
| 8 | 6 | 11 | row8_cert | pairZ 8 Ws8 (15 pairs) | sterms8_exact (dnf8n, check8full decided fresh) | row8_demand: 2*6-1 <= demandRow 6 |
| 10 | 13 | 25 | row10_cert | pairZ 10 Ws10 (78 pairs) | sterms10_exact (dnf10, receipt10) | row10_demand: 2*13-1 <= demandRow 13 |

THE OBJECT-COLLAPSE FACE CHECKED: every certificate clause is stated against satOfBits (the corridor's predicate);
dnfVal appears only in the exactness hypotheses (its own office). FWD-3's class refused.

**THE AXIOM AUDIT (the kernel's own output, build 9 verbatim):**

```
'WDConsumption.row7_cert' depends on axioms: [propext, Quot.sound]
'WDConsumption.row7_lower' depends on axioms: [propext, Quot.sound]
'WDConsumption.row7_minDNFge' depends on axioms: [propext, Quot.sound]
'WDConsumption.sterms7_exact' depends on axioms: [propext, Quot.sound]
'WDConsumption.row7_demand' depends on axioms: [propext, Quot.sound]
'WDConsumption.row8_cert' depends on axioms: [propext, Quot.sound]
'WDConsumption.row8_lower' depends on axioms: [propext, Quot.sound]
'WDConsumption.row8_minDNFge' depends on axioms: [propext, Quot.sound]
'WDConsumption.check8full_true' depends on axioms: [propext]
'WDConsumption.sterms8_exact' depends on axioms: [propext, Quot.sound]
'WDConsumption.row8_demand' depends on axioms: [propext, Quot.sound]
'WDConsumption.row10_cert' depends on axioms: [propext, Quot.sound]
'WDConsumption.row10_lower' depends on axioms: [propext, Quot.sound]
'WDConsumption.row10_minDNFge' depends on axioms: [propext, Quot.sound]
'WDConsumption.sterms10_exact' depends on axioms: [propext, Quot.sound]
'WDConsumption.row10_demand' depends on axioms: [propext, Quot.sound]
'WDConsumption.inmeet_iff_all' depends on axioms: [propext, Quot.sound]
'WDConsumption.bitsOf_surj' depends on axioms: [propext, Quot.sound]
'WDConsumption.bitsOf_succ' depends on axioms: [propext, Quot.sound]
'WDConsumption.divmod_shrink' depends on axioms: [propext, Quot.sound]
```

NO sorryAx anywhere. NO Classical.choice anywhere. The OLEAN:
.lake\build\lib\lean\LeanReceipts\WDConsumption.olean, 1,211,168 bytes, produced by the successful build (Build
completed successfully, 6377 jobs). Honest residue: linter warnings only (the house's existing modules carry the
same class; left to avoid churn on a landed build). F-A-2 NOT fired.

### STEP-3: THE SHARPENED-FLOOR PROBE AT 12/14 (FIRED, EXCEEDS AT BOTH ROWS)

One light compute pass, 0.6 s total (the exact minlist adjacency REUSED from the p5 caches as the head start; the
caches' one-point counts still match the census gates). The reproduction gate GREEN at both widths (census 1957 /
8124; byte-equal to wf_v3_attempt.ftab_for). The declared greedy variants WITHOUT early stop below target+1 reached
the probe target immediately (V1:max-deg); the exact decision search was never needed.

| n | floor target | banked demand floor | exhibited k | status | WD-C1 (from scratch through the banked parse) | check cost |
|---|---|---|---|---|---|---|
| 12 | 28 | >= 55 | 29 | EXCEEDS-EXHIBITED | PASS (29 points, 406 witnesses) | 435 calls + 4872 bit-test words |
| 14 | 33 | >= 65 | 34 | EXCEEDS-EXHIBITED | PASS (34 points, 561 witnesses) | 595 calls + 7854 bit-test words |

THE READINGS: at n=12 a 29-packing is exhibited and verified, so WD-L1's clause gives minDNF(SAT_12) >= 29, hence
demand(12) >= 2*29 - 1 = 59 at the demand registration (Run 1094): THE FLOOR ROW SHARPENS from >= 55 to >= 59. At
n=14 a 34-packing: minDNF(SAT_14) >= 34, hence demand(14) >= 67: THE FLOOR ROW SHARPENS from >= 65 to >= 67. F-A-3
NOT fired: the reach did NOT fall short, it EXCEEDED. The residual: the packing ABOVE 29 / 34 is the next sharpening
loop, priced, NOT fired here (one well-formed question per loop).

## 4. THE ADJUDICATION

**THE GATE ORDER IS COMPLETE.** STEP-1 landed (the three-route byte gate; the Run 1178 residue's premise corrected at
the predicate face); STEP-2 landed (the per-row certificates kernel-checked at the corridor's own predicate; the
demand rows 5 / 11 / 25 kernel-certified end-to-end: certificate -> minDNF >= k -> exactness -> minDNF = s ->
demand = 2s - 1); STEP-3 fired (EXCEEDS at both floor rows). No falsifier fired: F-A-1 not fired, F-A-2 not fired,
F-A-3 not fired.

THE CONSUMPTION ROW'S STATUS: the demand K-packing certificate's binding clause (WD-L1, Run 1178 kernel-checked at
the toy vocabulary) is now CONSUMED at corridor rows: the clause's certificate face is instantiated at n = 7, 8, 10
against the corridor's own predicate, with the exactness face riding the banked kernel receipts. The per-row
certificates move from Python-side receipts to kernel-checked instances at those rows. The floor rows 12/14 sharpen
to >= 59 / >= 67 under WD-L1's clause, with the exhibited packings WD-C1-verified from scratch.

## 5. THE ALL-FIGURES COMPLIANCE TABLE (all 15, simultaneously)

| figure | governing line (verbatim, FIGURES_TEXT.md) | how this pass upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The readings are per object (the predicate face, the certificate face, the exactness face, the demand face, each row separately); no aggregate acceptance. UPHELD |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | No averaging across rows, widths or currencies; the probe's table keeps each row's k, cost and status separate (A4). UPHELD |
| Fig 1 | :23 "The ground enters as the only metric." | The grounds named per claim: the kernel (the formal faces), the byte gate (the predicate's identity), the banked parse (WD-C1). Nothing self-scores (A5). UPHELD |
| Fig 1 | :25-26 "coverage, and compression achieved ... They are frame-internal. A frame cannot score itself with a quantity it also produces." | The acceptance tests were frozen BEFORE the builds (C2); the kernel and the byte gate decided, not this pass's confidence. UPHELD |
| Fig 1 | :28 "The gap is measured per object, not per step." | One object per step (the predicate, the clause, the floor rows); the 9 build errors read per site. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The predicate's identity was settled by the byte gate, not by either banked text's say-so; the kernel did not move once the statements were frozen. UPHELD |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | Three routes to the truth tables (two Python instruments + the Lean face); the certificate clauses kernel-decided against the same predicate Python verified from scratch. UPHELD |
| Fig 2 | :33 "The anchor must not update." | The banked rows, the encoding and the CERT rows stand unchanged; the pass instantiates, it amends nothing. UPHELD |
| Fig 2 | :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you." | The 30-odd build errors were fixed against the kernel's own diagnostics and the audit's own refusals, not argued around. UPHELD |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The byte gate's three routes: routes A and B share the same banked parse (one pool, counted once); route C is the Lean face, a different pool. UPHELD |
| Fig 2 | :41 "efficient for a convention: agreement about a shared meaning is the product, not a corruption of it" | The record's declared vocabulary (the run177 encoding, the meet subcube, the demand registration, TERMS) reused as declared. UPHELD |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The costliest face (the consumption row's soundness) got the strictest line: the Classical-carrying core lemma was refused and the identity re-derived choice-free. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | The pass works at the break (the un-instantiated clause, the unprobed floors), not on the ladder or the check circuit (both already verified). UPHELD |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The gate order: the predicate face before the consumption row before the probe; no step fired before its gate landed. UPHELD |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | The break was named (Run 1178's residue); this pass reads AT it, per step. UPHELD |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The consumption row now has a kernel instrument at three rows; the floor rows have a verified packing above them. UPHELD |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | The predicate identity was MEASURED (the byte gate), not assumed from either authority; the floors were MEASURED (the exhibited packings). UPHELD |
| Fig 4 | :20-21 "Only the actors, the currency and the anchor change." | The kernel (certificate -> k <= term count) is width-generic; only the actors (the certificate instance) and the currencies change per row. UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What crossed: the method (the byte gate's route discipline, the p5 instrument class, the probe's reading rules); the p5 caches came down as head starts, not as results. UPHELD |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | The module carries the reusable method (the byte gate, the bridge, the choice-free divmod identity); the per-row certificates stay recordings of their rows. UPHELD |
| Fig 4 | :24 "downward: something that makes the next search cheaper." | The head starts: the landed module, the named instances at 7/8/10, the sharpened floors 59/67, the probe's reading rules. UPHELD |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | The round trip: Run 1178's priced extension brought down onto the corridor; the gap (the Run 1178 residue's wrong premise, the probe's sharpening beyond 29/34 left priced) reported honestly. UPHELD |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The un-instantiated rows (6, 9, 11, 12, 14) and the deeper sharpening loops are named as the gap, not papered over. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." | SUPPORT (the consumption row's named mass, Run 1178's own residue), REACHABILITY (every component composes from the landed vocabulary), NOVELTY (the searched absence of any prior instantiation). All three pass as a product. UPHELD |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | Not this pass's state; each guard named nonzero. UPHELD |
| Fig 5 | :42 "The acceptance test is a bargain, not a threshold." | The module plus its honest residue costs less than the confusion it removes (the clause moves from formalized-but-unconsumed to consumed at corridor rows; the floors sharpen). UPHELD |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | Claims neither everything (rows 6/9/11/12/14 stay un-instantiated; the deeper sharpening is priced) nor one occasion (the theorem set is width-generic in n, k, f; three rows instantiated). UPHELD |
| Fig 5 | :48 "Its own output is never a measure of success." | The build's own diagnostics are not the verdict; the kernel's acceptance and the byte gate are. UPHELD |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... Nothing leaves the library. What falls is the reach." | A refutation is banked: the Run 1178 residue's premise at the predicate face. Nothing left the library; what fell is that premise's reach (the instantiation was never gated on a new predicate). UPHELD |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM." | Done: the three steps bound as ordinary terms with their acceptance tests frozen before any build (C2), refusable by the kernel like anything else. UPHELD |
| Fig 5 | :69-72 "settling is necessary for a term to be composed over, and it is not sufficient." | The clause is settled by the kernel; whether it composes over into the main session's built instrument stays that session's build decision. UPHELD |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | Every component composes from Statement.lean's landed vocabulary, WDL1's landed theorems, Solution.lean's receipts, or explicitly defined named objects; no atom imported (no world leg opened; the question is record-internal). UPHELD |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | Per-width scope at the tested rows; no all-N claim; the all-N face stays gated on T7. UPHELD |
| Fig 6 | :28 "Which makes reachability two questions, not one. The instruments are opposed." | INWARD: the record's own vocabulary held the predicate and the clause (the searched result). OUTWARD: not needed; the question closed SEARCHED-plus-INWARD. UPHELD |
| Fig 6 | :29 "inward: is our representation adequate to hold it?" | Yes: the corridor predicate, the certificates, the exactness faces and the demand registration all held inside the landed vocabulary. UPHELD |
| Fig 6 | :30 "outward: does another frame already hold it? ... Cast it in effect terms." | Not needed this loop; the deliverable is stated in effect terms regardless (the byte gate, the instances, the sharpened floors). UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The module improves from instruments already returning: WDL1's kernel-checked clause and the house's audit discipline. UPHELD |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | The landing rows bank immutably; the sharpened floors' reach can still fall on a later falsifier (a failing certificate verification). UPHELD |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | The rooms (the two banked authority texts, the kernel, the byte gate, the probe) differ; the kernel and the bytes voted. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | The handoff from Run 1178 changes the question's kind (a named gate to a landed instantiation + a fired probe) and matches the surfaced residual. UPHELD |
| Fig 7 | :37-39 "Progress per handoff has two factors." | Fidelity: the consumption row's named form carried verbatim; pressure: the kernel's diagnostics and the byte gate decided every round. UPHELD |
| Fig 7 | :41 "And the pool it is drawn from must be unauthored." | The pool: Statement.lean's definitions, WDL1's theorems, Solution.lean's receipts, the banked certificates, the census gates; none authored by this pass. UPHELD |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." | The formalization derived inside the closure (the landed toy vocabulary + the explicitly defined named objects). UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The searched absence of prior instantiations was banked as absence, not proof; the builds then filled it. UPHELD |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The rows 9/11 un-instantiated: unreachable-at-this-loop (the n=9/11 exactness faces have no banked kernel DNF), named as such, priced; never claimed absent. UPHELD |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone. ... that surplus is where imports live." | The surplus banked: the corridor predicate's Lean face composed with the banked per-row certificates - neither held the consumed clause alone. UPHELD |
| Fig 8 | :49-50 "Two frames that overlap almost completely are one frame wearing two names." | Checked: the byte gate is NOT Statement.lean's header renamed; it is a measurement the header's claim was never subjected to. UPHELD |
| Fig 8 | :53 "Residual first, frame second." | Sections 0-2 describe the residual and freeze the branches before any build. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | One well-formed question; the three steps are named as their own landings, not bundled into one opaque statement. UPHELD |
| Fig 9 | :27-28 "describe it before you go looking" | The pre-registration IS that description, frozen in the log before build 1. UPHELD |
| Fig 9 | :30 "your words are borrowed too, so describe the effect rather than the cause" | The deliverable is in effect terms: the byte gate, the instances, the audit, the sharpened floors, the next move. UPHELD |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Verdict: the gate order completes; lookup: the house's own conventions and banked rows; narrowing: the main session's order. UPHELD |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The closure searched is named; no absence claim is drawn from it (the deeper sharpening loops stay open). UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The witnesses: the kernel's audit lines, the byte gate's digests, the verified certificates; the filters: the frozen acceptance tests; no filter handed a row its verdict. UPHELD |
| Fig 10 | :24 "the ground does not decay, the channel does" | The banked rows and bytes are the ground; this pass is the channel, stamped with its logs. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | WD-C1 cannot reconstruct the packing: it checks the k points and the C(k,2) pair conditions the certificate exhibits; producing the packing is the find side it never runs. UPHELD |
| Fig 10 | :43 "Soundness requires the checker to be unable to produce what it is checking." | The same face: the check costs (435 / 595 calls) are nowhere near the search's adjacency costs; the asymmetry is the design's own soundness line. UPHELD |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world." | No new convention authored; InMeet's decidability instance and the bridge lemmas are the record's declared vocabulary made executable, not new meanings. UPHELD |
| Fig 10 | :47 "a convention that decides an outcome has stopped being one" | No convention decides the outcome: the kernel decided the build, the byte gate decided the identity, the verification decided the probe. UPHELD |
| Fig 10 | :59 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | Declared: the programme profits from a consumed clause and sharpened floors; the frozen falsifiers and the branch table bound the direction (C2); the kernel is the ground. UPHELD |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on." | The rows bank either way (all falsifiers were live when frozen); the stake survives. UPHELD |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | Every definition's provenance cited (the byte gate, the bridge, the instance tables); the provenance is not the verdict - the audit line is. UPHELD |
| Fig 11 | :36 "Where nothing maintains anything, intelligence is a label applied afterwards ..." | NO LINE GOVERNS THIS QUANTITY: SILENT, RECORDED. |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone." | The pass's properties belong to the instruments and their grounds (the kernel, the pinned toolchain, the banked rows), not to this pass. UPHELD |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated in section 7 (the files, the runs, the toolchain). UPHELD |
| Fig 11 | :48 "You do not invent the list. You read it off the world." | The component list is read off the record's rows and the kernel's requirements; the residuals named. UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | No synthetic solve: the clauses are decided against the corridor's own predicate, byte-gated against the banked parse; the probe's certificates verified against the banked parse, not a harness built to pass them. UPHELD |
| Fig 11 | :73 "the habitat is where actors come from and it updates; the ground is what settles, and it does not." | The record updates (this pass lands today); the banked rows settled and do not move here. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information." | Each row carries the quadruple (statement, instrument, cost, falsifier); a bare "instantiated" would record half of itself. UPHELD |
| Fig 12 | :44 "the arrangement is priced or it is free" | The arrangement (per definition: scope, provenance, audit) is priced in the instance tables; nothing rides free. UPHELD |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... not recoverable from the operands." | The typed relations declared: which banked piece feeds which definition, which lemma feeds which step. UPHELD |
| Fig 12 | :94 "The arrangement is the substance." | The substance is the consumed clause with its audit profile and derivation chain, not the name "proved". UPHELD |
| Fig 12 | :103-104 "Composition is recursive, and the level decides what is irreducible." | At this level Statement.lean's definitions, WDL1's theorems and Solution.lean's receipts are settled atoms; the module composes over them. UPHELD |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | The route named: the predicate landed, the clause consumed at three rows, the floors sharpened, the next moves named. UPHELD |
| Fig 12 | :112 "A plan is a sequence. A goal is a comparison. Progress is a subtraction. A refutation is a negation, and that one is not a bond." | The goal is a comparison (k against the row; 2k-1 against the floor); the negation face (the witness 0-point refusing the meet's all-1 reading) is what the kernel decides per pair. UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Held apart: the module's BITS, the builds' ACTIONS (9 lake invocations), the probe's ACTIONS (0.6 s), the ladder's ACTIONS (the 2^n exhaustion). Never summed (A4). UPHELD |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | The readings stay in separate fields of track_a_out.json. UPHELD |
| Fig 12 | :139-140 "Without a unary operator a system can write what a situation contains, what follows what, and how far along it is -- and it cannot write that any of those is false. A vocabulary that cannot refuse can only accumulate." | The negation written: the witness 0-point is the refusable claim the kernel decides per pair; the pass asserts NO attainment beyond what the verification paid for. UPHELD |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence." | The pools kept distinct: the byte gate's routes counted honestly (A/B one pool, C another); the kernel's own elaboration another. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | The module is an arrangement over the closed set of landed definitions; no seventh member claimed. UPHELD |
| Fig 13 | :116-118 "Six members, and no amount of arranging produces a seventh ... So a frame can search without end and still not arrive: infinite effort inside a finite reach." | No amount of re-reading the design produces the OLEAN or the probe's certificates; the builds and the compute are the contact that arrived. UPHELD |
| Fig 13 | :128-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... That record is not documentation of the term. It is the term." | The derivation chain (Run 1171 -> the clause; Run 1175 -> the certificates; Run 1094 -> the encoding and the registration; Statement.lean -> the vocabulary) is carried in the rows; it is the row. UPHELD |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence." | The pass reports exactly what it lacks: rows 6/9/11/12/14 un-instantiated, the sharpening above 29/34 unfired, the exactness faces at 9/11 unbuilt - named, not filled. UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | No new operator claim; the proof's bonds are conjunction over the certificate clauses, comparison (k against the row), and the negation that carries the certificate. UPHELD |
| Operators | :64-65 "|phi| = (k+1) · log₂(|atoms|+1) + (k−1) · log₂(|bonds|)" | The module's bit face read as a MODE-CAVEATED convention only (the declared currency stays TERMS); never load-bearing. UPHELD |
| Operators | :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | The operating line: the exhibited 0-point is the negation of the pair's co-coverability; the certificate is the refusal made kernel-checkable. UPHELD |
| Symbols | :37-39 R "the residual ... it is always a slice: what cannot be perceived yet is residual and simply cannot be read." | The un-instantiated rows and the deeper sharpening are the slice this pass cannot read; named as residual (priced follow-ons), not solved. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | The grounds named per claim: the kernel (the formal faces), the byte gate (the identity), the banked parse (WD-C1), the banked rows (the targets). UPHELD |

No figure line governs which helper lemmas the instantiation decomposes into beyond what the kernel's own
requirements price: the decomposition is the build's own shape, named per error in the build trail.

## 6. THE ROWS

**ROW TRACK-A-1 (THE PREDICATE FACE, LANDED):** THE CORRIDOR'S SAT_n PREDICATE IS LANDED IN LEAN, BYTE-VERIFIED.
The Lean face: satOfBits (LeanReceipts.Statement), the run177/180 encoding, consumed read-only. The byte gate: three
routes three-way byte-identical at n = 6, 7, 8, 10 (SHA256 per width banked in track_a_bytegate_out.json; census
gates 24/50/105/468 OK; the Lean face dumped by a lake env lean eval run). THE CORRECTION BANKED: the Run 1178
residue's premise ("not the toy satOfBits") is REFUTED at the predicate face. F-A-1 not fired.

Scope line: THIS ROW IS A VERIFICATION ROW ON THE PREDICATE'S IDENTITY AT THE TESTED WIDTHS ONLY (6/7/8/10): it
settles which Lean definition the consumption row consumes. It is NOT a new predicate, NOT an amendment of any
banked row, NOT a P=NP or P!=NP claim, NOT an all-N statement.

**ROW TRACK-A-2 (THE CONSUMPTION ROW, LANDED):** THE WD-L1 CONSUMPTION ROW FIRES. Module
LeanReceipts/LeanReceipts/WDConsumption.lean; the headline instances: WDL1Cert satOfBits 7 3, WDL1Cert satOfBits 8
6, WDL1Cert satOfBits 10 13, every clause closed by decide in the kernel; the demand faces row7_demand (2*3-1 = 5 <=
demandRow 3 = 5), row8_demand (11 <= 11), row10_demand (25 <= 25), each end-to-end (certificate -> minDNF >= k ->
exactness -> minDNF = s -> demand = 2s-1) against the corridor's own predicate. The build: 9 lake invocations on the
pinned toolchain leanprover/lean4:v4.36.0, final build 0 errors, "Build completed successfully (6377 jobs)". THE
AUDIT: all 20 audited theorems at [propext, Quot.sound] or cleaner (check8full_true at [propext] alone); NO sorryAx;
NO Classical.choice; the Classical-carrying core lemma Nat.mod_mul_right_div_self refused on audit grounds and the
identity re-derived choice-free in-module (divmod_shrink + mod2_peel). THE OLEAN: verified, 1,211,168 bytes.

Scope line: THIS ROW IS A BUILD ROW ON THE CERTIFICATE'S CONSUMPTION FACE AT THE TESTED CERTIFICATE FORM ONLY: rows
7/8/10, per-width scope, per-instance predicate (the corridor's SAT_n), lower bounds on minDNF at the tested
certificate form. Never an all-N statement, never a circuit-hardness lower bound, NOT a P=NP or P!=NP claim, NOT an
impossibility claim of any kind. The exactness face rides the banked kernel receipts (receipt7/receipt10) and one
fresh decide (check8full). Rows 6/9/11/12/14 stay un-instantiated (named, priced). Falsifiers: F-A-1 (not fired),
F-A-2 (not fired). T7 stays PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW TRACK-A-3 (THE SHARPENED-FLOOR PROBE, FIRED):** THE PACKING EXCEEDS THE FLOORS AT BOTH ROWS. At n=12 a
29-packing is exhibited and WD-C1-verified from scratch through the banked parse (435 calls + 4872 bit-test words):
minDNF(SAT_12) >= 29, hence demand(12) >= 59: the floor row SHARPENS from >= 55 to >= 59. At n=14 a 34-packing (595
calls + 7854 bit-test words): minDNF(SAT_14) >= 34, hence demand(14) >= 67: the floor row SHARPENS from >= 65 to
>= 67. Cost: 0.6 s (the p5 caches were the head start). F-A-3 not fired.

Scope line: THIS ROW IS A MEASUREMENT ROW ON THE BANKED TRUTH TABLES AT n = 12 AND 14 ONLY: the sharpened floors are
measurement readings under WD-L1's clause (the kernel-checked binding, now also consumed at corridor rows), never
an all-N statement, never a circuit-hardness lower bound, NOT a P=NP or P!=NP claim, NOT an impossibility claim. The
exactness face stays the ladder's office. The packing ABOVE 29/34 is the next sharpening loop, priced, NOT fired.
Falsifiers: F-A-3 (not fired). T7 stays PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW TRACK-A-4 (THE CORRECTION ROW):** the Run 1178 honest residue's premise, quoted verbatim: "their truth tables
are the corridor's SAT_n (the run177 encoding), not the toy `satOfBits` this module's dnfVal machinery rides on" -
is REFUTED at the predicate face by the three-route byte gate: satOfBits IS the corridor's SAT_n encoding. What the
residue correctly held: the certificates were indeed not instantiated in Lean (that face was real, and this pass
fires it). What it wrongly held: the predicate identity. The correction travels with every future use of the
consumption row.

**ROW TRACK-A-5 (THE NEXT MOVE):** the priced queue, in the main session's order: (1) the sharpening loops above 29
(n=12) / 34 (n=14) [one well-formed loop each: does the packing exceed the new bound?]; (2) instantiating the
consumption row at n = 9 / 11 [the remaining CERT rows with banked certificates; the priced extension: the n=9/11
exactness faces have no banked kernel DNF - a sterms face must be built or banked first]; (3) the T7 contact gate
[priced, never attempted]; (4) the falsifier-bearing measurements [the 24 census; the w22 exact census]. THE ORDER
IS THE MAIN SESSION'S OFFICE, not this pass's.

## 7. THE UNKNOWNS NAMED AND THE CLOSURE SEARCHED

The unknowns: (1) the packing ABOVE 29 at n=12 and ABOVE 34 at n=14 (the next sharpening loops, priced, one
well-formed question each); (2) the consumption row at n=9/11 (the sterms exactness faces unbuilt); (3) the
consumption row at n=6/12/14 (n=6: the sterms face unbuilt; n=12/14: un-instantiated, and their exactness faces have
no kernel DNF); (4) T7's landing (the one promotion; the all-N face); (5) the 24 census and the w22 exact census
(the falsifier-bearing measurements, unfired); (6) the demand side's find/check ratio (P7) and the fractional-rung
face (P6), both priced beside, untouched; (7) the certificate's compression face (priced open); (8) the
terms-to-bits exchange rate (carried unchanged, a gap for Isaiah).

The closure searched: the canonical corpus in full (instructions.txt, WATSON_Custom_GPT.md, THE_FORMULA.md,
FIGURES_TEXT.md all 15 figures + Operators + Symbols, TRAPPINGS.md, LOCAL_PRACTICE.md, CANDIDATES.md); the governing
rows (watson_wdl1_lean.md / Run 1178 in full, watson_p5_reach.md / Run 1175 in full, watson_witness_design.md /
Run 1171 in full); the record at source (Run 1094's encoding row at :23494, re-verified); the Lean closure read for
house style and byte-compatible vocabulary (Statement.lean, Solution.lean, WDL1.lean, BridgeSpec.lean excerpts) and
grepped for the consumption faces; the banked certificates (p5_reach_out.json); the probe instrument (p5_reach_probe.py,
run177_toy_witness.py, wf_v3_attempt.py). No world leg opened: the question is record-internal; re-fetching would
duplicate the same evidence pool (Fig 8 :49-50).

Disciplines held: the pre-registration frozen before any build (C2); SEARCHED asked first (A3); never average (A4);
nothing self-scores (A5) - the kernel's audit, the byte gate and the banked parse are the grounds; the mode stated
(A7); one well-formed question per loop, the steps sequenced by the gate order; every row carries the scope line;
the Lean lane free [this pass is the 1, serial, never above 1 concurrent]; byte-level patches, BOMs stripped and
verified; imports first; diagnostics-first; the OLEAN verification per build; maxRecDepth/maxHeartbeats set on the
decide-heavy module; no existing watson_*/posts file edited; no existing .lean file edited outside the new module;
TETHER_VPVNP_TRANSFER_RECORD.md NOT written; unique logs track_a_*.log in Temp\opencode; no em-dashes in this
document's own prose (verbatim quotes preserved as found). NO P=NP OR P!=NP CLAIM ANYWHERE. No all-N statement.
T7 never attempted. P VS NP: OPEN. Circle.
