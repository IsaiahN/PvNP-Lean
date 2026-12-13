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

---

# TRACK-A CONTINUATION - THE SHARPENING LOOPS FIRE AGAIN AT 12/14 AND THE CONSUMPTION ROW EXTENDS TO 9/11 (the construction path's dedicated campaign, the follow-up pass to the run above)

Date: 2026-12-11. One subagent pass, two loops in the lane's order. Files: scripts/track_a_cont_sharpen.py,
scripts/track_a_cont_price.py, scripts/track_a_cont_bytegate.py (all new), the eval dump
track_a_cont_bytegate_eval.lean (Temp opencode, new), this APPEND (Run 1220's content above untouched),
track_a_cont_out.json (new). LeanReceipts/LeanReceipts/WDConsumption.lean EXTENDED IN PLACE (the one permitted
.lean; Run 1220's landed content byte-preserved, sections SS7 ROW 9 / SS8 ROW 11 / SS9 audit added, the header's
scope and instance lines updated). Logs: Temp\opencode\track_a_cont_prereg_20261211.log, track_a_cont_sharpen_*.log,
track_a_cont_price_*.log, track_a_cont_bytegate_*.log, track_a_cont_bytegate_lean_dump.txt,
track_a_cont_lean_build1_20261211.log (1 lake invocation). TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main
session stamps). No other existing watson_* or .lean file touched.

Mode: **grounded** (A7). The banked rows settle the targets; the kernel is the arbiter for the formal faces (the
audit below is the kernel's own output, quoted from the build log); the byte gate is the anchor at the new widths;
the banked parse is the ground for WD-C1. Nothing in this pass scores itself.

## 0. THE QUESTIONS (two loops, the lane's order: LOOP-1 adjudicated before LOOP-2 fired)

[LOOP-1] CAN THE SHARPENED FLOORS SHARPEN FURTHER? Do packings ABOVE 29 (n=12) and ABOVE 34 (n=14) exist, exhibited
and WD-C1-verified through the banked parse? (Run 1220's Row TRACK-A-3 named residual: "the packing ABOVE 29/34 is
the next sharpening loop, priced, NOT fired here.")

[LOOP-2] CAN THE CONSUMPTION ROW INSTANTIATE AT n = 9 / 11? Their exactness faces have NO banked kernel DNF (Run
1220's delivery: "a sterms face must be built or banked first"): can the exactness faces be kernel-decided directly,
the search space priced first, or does the missing banked DNF block the row?

Effect terms: LOOP-1 decides whether the floor rows 12/14 sharpen again (demand >= 2k-1 for an exhibited verified
k); LOOP-2 decides whether the demand rows 19 / 41 join 5 / 11 / 25 as kernel-certified end-to-end, extending the
consumption row's coverage from three CERT rows to five. Cost of a wrong reading: a floor sharpened without a
verified packing would re-price the demand lane's reach; an instance at a byte-unverified width would be the
predicate face's object collapse class. Undoable: the module is one file, rebuildable; the floors are measurement
readings, re-readable.

## 1. SEARCHED (A3, first)

- THE LANE: 0 lean/lake processes at this pass's start. THE LANE FREE. All lean work serial (one eval dump, one
  build; never concurrent).
- LOOP-1's instruments: the p5 caches p5_reach_adjcache_n12.npz / n14.npz (the head start, Run 1175); the banked
  Run 1220 packings (track_a_floorprobe_out.json cert_X: 29 points at n=12, 34 at n=14, both WD-C1-PASS banked);
  the sharpen script's reading rules (Run 1220's own). SEARCHED verdict: no prior row probed ABOVE 29/34; the
  absence is a banked SEARCHED result, not a proof of absence (Fig 8 :39).
- LOOP-2's discovery that shaped the step: THE MISSING BANKED KERNEL DNF WAS NEVER MISSING AS A BANKED OBJECT. The
  record's ladder bank (measure_ladder_691113_rungs.jsonl) holds the COLLAPSE covers at n=9 (sparse, s=10, 10
  patterns) and n=11 (sparse, s=21, 21 patterns), byte-verified over all inputs by the banked
  measure_ladder_collapse_check instrument. What was missing was the LEAN FACE only: no dnf9/dnf11 definition and
  no sterms face existed in the Lean closure (grep: Statement.lean carries dnf7/dnf8n/dnf10 and
  check7/check8full/check10 only; Solution.lean's receipts cover those three widths). So the priced extension is a
  transcription plus one fresh decide per width, not a search.
- THE PRICING (before any decide): the exactness faces are range-alls: n=9 over 512 inputs (10-term DNF), n=11
  over 2048 inputs (21-term DNF). Banked benchmarks in the same closure: check8full (256 inputs, 6 terms) decided
  by rfl in Run 1220's build; check10 (1024 inputs, 13 terms) decided by rfl in Solution.lean (banked). n=9 sits
  between two landed rfl faces; n=11 is ~2x check10's input count and ~1.6x its term count, the named risk face
  (F-A6). The certificate decides: 45 pairs (n=9) / 210 pairs (n=11) against the landed n=10 benchmark of 78 pairs.
  The transcription gate ran FIRST: the two covers re-checked Python-side over ALL 2^9 / 2^11 inputs through the
  banked parse, 0 errors (track_a_cont_price).
- THE BYTE GATE AT THE NEW WIDTHS (F-A7's face): Run 1220's gate tested 6/7/8/10 only; 9/11 were untested. The
  gate ran BEFORE the build: routes A (run177 parse exec'd verbatim) / B (wf_v3_attempt.ftab_for) / C (Lean
  satOfBits via a lake env lean eval dump) THREE-WAY BYTE-IDENTICAL at n=9 (224 one-points, SHA256
  2c9cb715231497caa93e484feef4b930f9df51de6c78c1198ecac6d4d4660407) and n=11 (962 one-points, SHA256
  11488a332313e4554134cfb4c8e9440b99c094e3431eecb2c146b47e306d3398). GREEN.
- The demand faces' form: wdl1_demand (WDL1, kernel-checked, Run 1178): certificate + an attained exact minimum s +
  demand = 2*s - 1 give 2*k - 1 <= demand. At n=9: s = 10, demand row 19. At n=11: s = 21, demand row 41. The
  banked Run 1175 certificates: n=9 k=10 (10 points, 45 pair witnesses), n=11 k=21 (21 points, 210 pair
  witnesses), p5_reach_out.json, both margin-0 ATTAINED rows.

## 2. THE PRE-REGISTRATION (C2, frozen BEFORE any compute or build)

Frozen verbatim in track_a_cont_prereg_20261211.log before the first script ran. The falsifiers, stated FIRST:

- [F-A4] a packing exhibited but NOT WD-C1-verified -> REFUSED (the exhibition without the verification banks
  nothing).
- [F-A5] the packing verified but the WD-L1 clause's consumption fails at the new k -> the floor sharpening REFUSED
  at the consumption face.
- [F-A6] the n=9/11 exactness decide exceeds the decide budget -> the row PRICED-NOT-FIRED, the cost named.
- [F-A7] the kernel DNF produced but not byte-verified against the corridor's predicate -> REFUSED at the
  predicate face.

The branch tables: LOOP-1 (a) a packing above 29/34 verifies -> the floor sharpens again, the loop re-fires; (b)
no packing found above AND the exact search completes -> TIGHT-PROVEN, the floors STAND with the exhaustion's face
named; (c) the search cost explodes -> UNPROBED, priced-parked. LOOP-2 (a) the exactness faces kernel-decide ->
the demand rows 19/41 join 5/11/25; (b) the decide cost blocks -> PRICED-NOT-FIRED; (c) the predicate face blocks
-> REFUSED named. The reading rules: EXCEEDS banks only with a from-scratch WD-C1-verified certificate; TIGHT-PROVEN
only by a COMPLETED search; UNPROBED on budget exhaustion, never silently short.

## 3. THE WORK

### LOOP-1: THE SHARPENING SEARCH ABOVE 29 / 34 (LANDED, EXCEEDS AT BOTH ROWS)

One compute pass, 0.6 s total. The reproduction gate GREEN at both widths (census 1957 / 8124; byte-equal to
wf_v3_attempt.ftab_for). The adjacency RELOADED from the p5 caches (the head start). The declared escalation:

| n | probe target | V0 extension probes | greedy result | exhibited k | status | WD-C1 (from scratch through the banked parse) | check cost |
|---|---|---|---|---|---|---|---|
| 12 | 30 | the banked 29-clique has 0 single-vertex extensions | 30 (V1:max-deg) | 30 | EXCEEDS-EXHIBITED | PASS (30 points, 435 witnesses) | 465 calls + 5220 bit-test words |
| 14 | 35 | the banked 34-clique has 3090 extension vertices | 35 (V0:seed+ext, one vertex) | 35 | EXCEEDS-EXHIBITED | PASS (35 points, 595 witnesses) | 630 calls + 8330 bit-test words |

The exact decision search was never needed. F-A4 NOT fired: both packings verified before banking. F-A5
adjudicated: the clause's consumption face is kernel-checked and width-generic; the sharpening readings consume the
same clause; the one slip found on this face is Run 1220's own Python-side arithmetic at n=12 (the correction row
below names it). THE READINGS: minDNF(SAT_12) >= 30, hence demand(12) >= 2*30 - 1 = 59. minDNF(SAT_14) >= 35,
hence demand(14) >= 2*35 - 1 = 69. The loop re-fires (above 30 / 35): priced, one well-formed loop each, NOT fired
here.

### LOOP-2: THE CONSUMPTION ROW AT 9 / 11 (LANDED)

The byte gate at 9/11 first (GREEN, three-way; digests above; F-A7 NOT fired). Then the module extension:
LeanReceipts/LeanReceipts/WDConsumption.lean extended in place. New per row: dnf9 / dnf11 (the banked COLLAPSE
covers' patterns, verbatim, MSB-first), check9full / check11full (the range-all over all 512 / 2048 inputs),
check9full_true / check11full_true (decided fresh), sterms9 / sterms11, sterms9_dnf / sterms11_dnf (the dnfVal
bridge), sterms9_exact / sterms11_exact (the exactness faces, via bitsOf_surj), X9/Z9 (10 points, 45 pair
witnesses) and X11/Z11 (21 points, 210 pair witnesses) from the banked Run 1175 cert_X / cert_pairs, the clause
faces row9_cert / row9_lower / row9_minDNFge and row11_cert / row11_lower / row11_minDNFge, and the demand faces:

- row9_demand: 2 * 10 - 1 = 19 <= demandRow 10 = 19
- row11_demand: 2 * 21 - 1 = 41 <= demandRow 21 = 41

THE OBJECT-COLLAPSE FACE CHECKED: every new certificate clause is stated against satOfBits (the corridor's
predicate, byte-gated at 9/11); dnfVal appears only in the exactness faces (its own office). FWD-3's class refused.

THE BUILD: 1 lake invocation, FIRST-INVOCATION 0 errors: "Build completed successfully (6377 jobs)". THE AUDIT
(the kernel's own output, build 1 verbatim, the twelve new theorems):

```
'WDConsumption.row9_cert' depends on axioms: [propext, Quot.sound]
'WDConsumption.row9_lower' depends on axioms: [propext, Quot.sound]
'WDConsumption.row9_minDNFge' depends on axioms: [propext, Quot.sound]
'WDConsumption.check9full_true' depends on axioms: [propext]
'WDConsumption.sterms9_exact' depends on axioms: [propext, Quot.sound]
'WDConsumption.row9_demand' depends on axioms: [propext, Quot.sound]
'WDConsumption.row11_cert' depends on axioms: [propext, Quot.sound]
'WDConsumption.row11_lower' depends on axioms: [propext, Quot.sound]
'WDConsumption.row11_minDNFge' depends on axioms: [propext, Quot.sound]
'WDConsumption.check11full_true' depends on axioms: [propext]
'WDConsumption.sterms11_exact' depends on axioms: [propext, Quot.sound]
'WDConsumption.row11_demand' depends on axioms: [propext, Quot.sound]
```

All 32 audited theorems in the module at [propext, Quot.sound] or cleaner; check8full_true / check9full_true /
check11full_true at [propext] alone. NO sorryAx anywhere. NO Classical.choice anywhere. The OLEAN:
.lake\build\lib\lean\LeanReceipts\WDConsumption.olean, 2,738,488 bytes, produced 12/11 4:13 PM. Honest residue:
linter warnings only (the same class as the house's landed modules; left to avoid churn on a landed build).
F-A6 NOT fired: the n=11 decide (the priced risk face) landed inside the single build's budget.

## 4. THE ADJUDICATION

**BOTH LOOPS LANDED, branch (a) each.** LOOP-1: the floors sharpen again (59 at n=12 via the 30-packing; 69 at
n=14 via the 35-packing); the re-fire is priced. LOOP-2: the exactness faces kernel-decided directly; the demand
rows 19 / 41 join 5 / 11 / 25 as kernel-certified end-to-end; the consumption row's coverage extends to FIVE CERT
rows (n = 7, 8, 9, 10, 11). No falsifier fired: F-A4 not fired, F-A5 adjudicated (the slip is Run 1220's Python-
side arithmetic, named in the correction row; the kernel-checked clause never failed), F-A6 not fired, F-A7 not
fired.

**THE CORRECTION ROW (the refutation is the deliverable):** Run 1220's Row TRACK-A-3 stated the n=12 reading as
"demand(12) >= 2*29 - 1 = 59". At the demand registration demand = 2*s - 1 (Run 1094; the same registration that
gives 2*28 - 1 = 55 and 2*34 - 1 = 67, both correct in that same row), 2*29 - 1 = 57. The 29-packing's honest
reading is demand(12) >= 57, sharpened by 2 from the banked >= 55, not by 4. THE VALUE >= 59 STANDS at n=12 - but
via THIS pass's 30-packing (2*30 - 1 = 59), not via the 29-packing. The correction travels with every future use
of the n=12 floor row. Nothing left the library; what fell is that one reading's arithmetic (Fig 5 :52-55).

## 5. THE ALL-FIGURES COMPLIANCE TABLE (all 15, simultaneously)

| figure | governing line (verbatim, FIGURES_TEXT.md) | how this pass upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The readings are per object and per row: the 30-packing, the 35-packing, the n=9 face, the n=11 face, each separate. UPHELD |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | No averaging: the two sharpening rows, the two new CERT rows and the correction each carry their own k, cost and status (A4). UPHELD |
| Fig 1 | :23 "The ground enters as the only metric." | The grounds named per claim: the kernel (the formal faces), the byte gate (the identity at 9/11), the banked parse (WD-C1). Nothing self-scores (A5). UPHELD |
| Fig 1 | :25-26 "coverage, and compression achieved ... They are frame-internal. A frame cannot score itself with a quantity it also produces." | The acceptance tests and falsifiers were frozen BEFORE any compute or build (C2); the kernel and the byte gate decided. UPHELD |
| Fig 1 | :28 "The gap is measured per object, not per step." | One object per loop; the loop-1 readings are per width, the loop-2 faces per width. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The predicate's identity at the NEW widths was settled by the byte gate before the build, not by the header's say-so; the banked covers were settled by the record's own byte-verified instrument. UPHELD |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | Three routes at 9/11 (A/B one banked-parse pool counted once, C the Lean face a different pool); the WD-C1 verification is independent of the greedy that found the cliques. UPHELD |
| Fig 2 | :33 "The anchor must not update." | Run 1220's landed rows stand unchanged; this pass instantiates and probes, it amends nothing (the one correction is a named arithmetic slip in a Python-side reading, not an amendment of the banked row's kernel content). UPHELD |
| Fig 2 | :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you." | The V0/V1 readings were checked against the from-scratch verification, not argued around; the arithmetic slip was named, not negotiated away. UPHELD |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The byte gate's pools counted honestly (A/B one pool, C another); the sharpening's search and verification are one search pool plus one parse pool. UPHELD |
| Fig 2 | :41 "efficient for a convention: agreement about a shared meaning is the product, not a corruption of it" | The record's declared vocabulary (the run177 encoding, the COLLAPSE cover form, the demand registration, TERMS) reused as declared. UPHELD |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The costliest faces got the strictest lines: the byte gate at the new widths BEFORE the build (F-A7); the transcription re-checked over ALL inputs before the decide. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | The pass works at the breaks (the unprobed above-29/34 face, the un-instantiated rows 9/11), not on landed links. UPHELD |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The gate order held: LOOP-1 adjudicated before LOOP-2; the byte gate before the build; the pricing before the decide. UPHELD |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | The breaks were named (Run 1220's priced residuals); this pass reads AT them. UPHELD |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The rows 9/11 now have a kernel instrument; the floors have verified packings above the old bounds. UPHELD |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | The floors are MEASURED (exhibited, verified packings); the rows 9/11 are MEASURED (the kernel's own decide). UPHELD |
| Fig 4 | :20-21 "Only the actors, the currency and the anchor change." | The kernel (certificate -> k <= term count) is width-generic; only the actors (the new instances) and currencies change per row. UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What crossed: the method (the probe's reading rules, the byte-gate discipline, the transcription gate); the p5 caches and the banked cliques came down as head starts, not as results. UPHELD |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | The module carries the reusable method (the decide-fresh exactness face from a banked cover); the per-row certificates stay recordings of their rows. UPHELD |
| Fig 4 | :24 "downward: something that makes the next search cheaper." | The head starts: the extended module (rows 9/11 landed), the sharpened floors 59/69, the verified 30/35-cliques as seeds, the re-fire's priced form. UPHELD |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | The round trip: the banked COLLAPSE covers brought down onto the Lean face; the gap (rows 12/14 still un-faced; the re-fire) reported honestly. UPHELD |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The un-faced rows 12/14 (no banked exact minDNF there) and the un-instantiated row 6 are named as the gap, not papered over. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." | SUPPORT (Run 1220's own named residuals), REACHABILITY (every component composes from the landed vocabulary plus banked covers), NOVELTY (the searched absence of any prior probe above 29/34 and any prior row at 9/11). All three pass as a product. UPHELD |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | Not this pass's state; each guard named nonzero. UPHELD |
| Fig 5 | :42 "The acceptance test is a bargain, not a threshold." | The two loops cost 0.6 s of compute and one first-invocation build, and remove two named residuals plus one arithmetic slip. UPHELD |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | Claims neither everything (rows 6/12/14 stay un-faced; the re-fire is priced) nor one occasion (the module's theorems are width-generic; five rows instantiated). UPHELD |
| Fig 5 | :48 "Its own output is never a measure of success." | The build's own diagnostics are not the verdict; the kernel's acceptance and the byte gate are. UPHELD |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over. Nothing leaves the library. What falls is the reach." | A refutation is banked: Run 1220's n=12 reading's arithmetic (the correction row). Nothing left the library; what fell is that reading's derivation. UPHELD |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM." | Done: both loops bound as ordinary terms with frozen falsifiers and branch tables before any work (C2). UPHELD |
| Fig 5 | :69-72 "settling is necessary for a term to be composed over, and it is not sufficient." | The rows 9/11 are settled by the kernel; whether they compose over into the main session's built instrument stays that session's build decision. UPHELD |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | Every component composes from Statement.lean's vocabulary, WDL1's theorems, the banked covers and the explicitly defined named objects; no atom imported. UPHELD |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | Per-width scope at the tested rows; no all-N claim; the all-N face stays gated on T7. UPHELD |
| Fig 6 | :28 "Which makes reachability two questions, not one. The instruments are opposed." | INWARD: the record's own bank held the covers and the certificates (the searched result). OUTWARD: not needed; the question closed SEARCHED-plus-INWARD. UPHELD |
| Fig 6 | :29 "inward: is our representation adequate to hold it?" | Yes: the covers held inside dnf9/dnf11 + sterms9/sterms11 with the bridge lemmas; the certificates held inside WDL1Cert. UPHELD |
| Fig 6 | :30 "outward: does another frame already hold it? ... Cast it in effect terms." | Not needed this loop; the deliverables are stated in effect terms regardless. UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The module improves from instruments already returning: the landed decide-fresh pattern (check8full), the p5 class, the house's audit discipline. UPHELD |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | The landing rows bank immutably; the floors' reach can still fall on a later falsifier (a failing verification). UPHELD |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | The rooms (the ladder bank, the banked certificates, the kernel, the byte gate, the parse) differ; the kernel and the bytes voted. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | The handoff from Run 1220 changes the question's kind (the priced residuals to landed rows) and matches the surfaced residual. UPHELD |
| Fig 7 | :37-39 "Progress per handoff has two factors." | Fidelity: the named residuals carried verbatim; pressure: the kernel, the byte gate and the parse decided every face. UPHELD |
| Fig 7 | :41 "And the pool it is drawn from must be unauthored." | The pool: the ladder bank, the banked certificates, Statement.lean's definitions, the census gates; none authored by this pass. UPHELD |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." | The formalization derived inside the closure (the landed vocabulary + the banked covers transcribed). UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The searched absence of prior probes above 29/34 banked as absence, not proof; the probe then found. UPHELD |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The rows 12/14 un-faced: NOT unreachable-at-budget - the exact minDNF there is unbanked (the covers do not exist in the record), an underived term, named as such. UPHELD |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone. ... that surplus is where imports live." | The surplus banked: the ladder bank's covers composed with the kernel-checked clause - neither held the end-to-end demand rows 19/41 alone. UPHELD |
| Fig 8 | :49-50 "Two frames that overlap almost completely are one frame wearing two names." | Checked: the transcription gate is NOT the ladder bank's own verification renamed; it is the transcription's byte face, a measurement the bank's instrument never ran on the Lean spelling. UPHELD |
| Fig 8 | :53 "Residual first, frame second." | Sections 0-2 describe the residuals and freeze the branches before any work. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | Two well-formed loops, sequenced; the correction is split from the sharpening (the clause vs the reading). UPHELD |
| Fig 9 | :27-28 "describe it before you go looking" | The pre-registration IS that description, frozen in the log before the first script. UPHELD |
| Fig 9 | :30 "your words are borrowed too, so describe the effect rather than the cause" | The deliverables are in effect terms: the verified packings, the sharpened floors, the extended coverage, the correction. UPHELD |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Verdict: both loops landed; lookup: the record's own banks; narrowing: the main session's order. UPHELD |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The closure searched is named; the re-fire (above 30/35) stays open. UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The witnesses: the kernel's audit lines, the byte gate's digests, the verified certificates; the filters: the frozen reading rules; no filter handed a row its verdict. UPHELD |
| Fig 10 | :24 "the ground does not decay, the channel does" | The banked rows and bytes are the ground; this pass is the channel, stamped with its logs. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | WD-C1 cannot reconstruct the packing: it checks the k points and the C(k,2) pair conditions the certificate exhibits; producing the packing is the find side it never runs. UPHELD |
| Fig 10 | :43 "Soundness requires the checker to be unable to produce what it is checking." | The same face: the check costs (465 / 630 calls) are nowhere near the search's adjacency costs; the asymmetry is the design's own soundness line. UPHELD |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world." | No new convention authored; dnf9/dnf11/sterms9/sterms11 are the record's banked covers made kernel-checkable, not new meanings. UPHELD |
| Fig 10 | :47 "a convention that decides an outcome has stopped being one" | No convention decides the outcome: the kernel decided the build, the byte gate decided the identity, the verification decided the probe. UPHELD |
| Fig 10 | :59 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | Declared: the programme profits from sharpened floors and extended coverage; the frozen falsifiers and branch tables bound the direction (C2); the kernel is the ground. UPHELD |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on." | The rows bank either way (all falsifiers were live when frozen); the stake survives. UPHELD |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | Every definition's provenance cited (the ladder bank, the certificates, the byte gate); the provenance is not the verdict - the audit line is. UPHELD |
| Fig 11 | :36 "Where nothing maintains anything, intelligence is a label applied afterwards ..." | NO LINE GOVERNS THIS QUANTITY: SILENT, RECORDED. |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone." | The pass's properties belong to the instruments and their grounds (the kernel, the pinned toolchain, the banked banks), not to this pass. UPHELD |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated in section 7 (the files, the runs, the toolchain, the banks). UPHELD |
| Fig 11 | :48 "You do not invent the list. You read it off the world." | The component list is read off the record's rows and the kernel's requirements; the residuals named. UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | No synthetic solve: the certificates are decided against the corridor's own predicate, byte-gated at 9/11; the packings verified against the banked parse, not a harness built to pass them. UPHELD |
| Fig 11 | :73 "the habitat is where actors come from and it updates; the ground is what settles, and it does not." | The record updates (this pass lands today); the banked rows settled and do not move here. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information." | Each row carries the quadruple (statement, instrument, cost, falsifier); a bare "sharpened" would record half of itself. UPHELD |
| Fig 12 | :44 "the arrangement is priced or it is free" | The arrangement (per definition: scope, provenance, audit) is priced in the tables; nothing rides free. UPHELD |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... not recoverable from the operands." | The typed relations declared: which banked cover feeds which dnf definition, which certificate feeds which row. UPHELD |
| Fig 12 | :94 "The arrangement is the substance." | The substance is the extended module with its audit profile and derivation chain, not the name "extended". UPHELD |
| Fig 12 | :103-104 "Composition is recursive, and the level decides what is irreducible." | At this level Statement.lean's definitions, WDL1's theorems and the banked covers are settled atoms; the module composes over them. UPHELD |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | The route named: the floors sharpened, the coverage extended to five rows, the correction named, the next moves stated. UPHELD |
| Fig 12 | :112 "A plan is a sequence. A goal is a comparison. Progress is a subtraction. A refutation is a negation, and that one is not a bond." | The goal is a comparison (k against the row; 2k-1 against the demand); the refutation (the n=12 arithmetic slip) is the negation that carried a correction. UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Held apart: the module's BITS, the compute's ACTIONS (0.6 s), the builds' ACTIONS (1 lake invocation), the byte gate's ACTIONS (1 eval). Never summed (A4). UPHELD |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | The readings stay in separate fields of track_a_cont_out.json. UPHELD |
| Fig 12 | :139-140 "Without a unary operator a system can write what a situation contains, what follows what, and how far along it is -- and it cannot write that any of those is false. A vocabulary that cannot refuse can only accumulate." | The negation written: the correction row refuses Run 1220's n=12 arithmetic; the pass asserts NO attainment beyond what the verifications paid for. UPHELD |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence." | The pools kept distinct: the byte gate's routes counted honestly (A/B one pool, C another); the kernel's own elaboration another. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | The module is an arrangement over the closed set of landed definitions and banked covers; no seventh member claimed. UPHELD |
| Fig 13 | :116-118 "Six members, and no amount of arranging produces a seventh ... So a frame can search without end and still not arrive: infinite effort inside a finite reach." | No amount of re-reading the banks produces the OLEAN or the verified packings; the build and the compute are the contact that arrived. UPHELD |
| Fig 13 | :128-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | The derivation chain (the ladder bank -> dnf9/dnf11; Run 1175 -> the certificates; the byte gate -> the predicate at 9/11; Run 1094 -> the registration) is carried in the rows; it is the row. UPHELD |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence." | The pass reports exactly what it lacks: rows 6/12/14 un-faced, the sharpening above 30/35 unfired, the exact minDNF at 12/14 unbanked - named, not filled. UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | No new operator claim; the proof's bonds are conjunction over the certificate clauses, comparison (k against the row; 2k-1 against the demand), and the negation that carries the certificates and the correction. UPHELD |
| Operators | :64-65 "|phi| = (k+1) · log₂(|atoms|+1) + (k−1) · log₂(|bonds|)" | The module's bit face read as a MODE-CAVEATED convention only (the declared currency stays TERMS); never load-bearing. UPHELD |
| Operators | :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | The operating line: the exhibited witness 0-points are the refusals the kernel decides per pair; the correction row is the record's refusal of its own arithmetic slip. UPHELD |
| Symbols | :37-39 R "the residual ... it is always a slice: what cannot be perceived yet is residual and simply cannot be read." | The rows 12/14's un-faced exactness and the sharpening above 30/35 are the slice this pass cannot read; named as residual (priced follow-ons), not solved. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | The grounds named per claim: the kernel (the formal faces), the byte gate (the identity at 9/11), the banked parse (WD-C1), the banked rows (the targets). UPHELD |

No figure line governs the transcription's decomposition into Lean Lit lists beyond what the banked cover's own
form prices: the mapping (0 -> Lit.zero, 1 -> Lit.one, * -> Lit.any, MSB-first) is the record's declared
vocabulary, byte-verified before use.

## 6. THE ROWS

**ROW CONT-1 (LOOP-1, THE SHARPENING, LANDED):** THE FLOORS SHARPEN AGAIN. At n=12 a 30-packing is exhibited and
WD-C1-verified from scratch through the banked parse (30 points, 435 witnesses; 465 calls + 5220 bit-test words):
minDNF(SAT_12) >= 30, hence demand(12) >= 2*30 - 1 = 59. At n=14 a 35-packing (35 points, 595 witnesses; 630 calls
+ 8330 bit-test words): minDNF(SAT_14) >= 35, hence demand(14) >= 2*35 - 1 = 69. Cost: 0.6 s total (the p5 caches
and the banked cliques were the head starts; the exact decision search was never needed). F-A4 not fired.

Scope line: THIS ROW IS A MEASUREMENT ROW ON THE BANKED TRUTH TABLES AT n = 12 AND 14 ONLY: the sharpened floors
are measurement readings under WD-L1's kernel-checked clause, never an all-N statement, never a circuit-hardness
lower bound, NOT a P=NP or P!=NP claim, NOT an impossibility claim. The exactness face at 12/14 stays un-faced
(no banked exact minDNF there). The packing ABOVE 30 / 35 is the next sharpening loop, priced, NOT fired.
Falsifiers: F-A4 (not fired). T7 stays PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW CONT-2 (THE CORRECTION ROW):** Run 1220's Row TRACK-A-3 n=12 reading "demand(12) >= 2*29 - 1 = 59" carries
an ARITHMETIC SLIP. At the demand registration demand = 2*s - 1 (Run 1094; the same registration that gives
2*28 - 1 = 55 and 2*34 - 1 = 67, both correct in that same row), 2*29 - 1 = 57: the 29-packing's honest reading is
demand(12) >= 57 (sharpened by 2 from >= 55, not by 4). THE VALUE >= 59 STANDS at n=12 via THIS pass's 30-packing
(2*30 - 1 = 59). The kernel-checked clause (2*k - 1 <= demand) never failed; the Python-side reading did. The
correction travels with every future use of the n=12 floor row.

Scope line: THIS ROW IS A CORRECTION ROW ON ONE PYTHON-SIDE ARITHMETIC READING ONLY; it amends no banked kernel
content, no banked row's scope, and no certificate. NO P=NP OR P!=NP CLAIM ANYWHERE. P VS NP: OPEN. Circle.

**ROW CONT-3 (LOOP-2's BYTE GATE AT THE NEW WIDTHS, LANDED):** the corridor's SAT_n predicate identity face
BYTE-VERIFIED at n = 9 and 11 BEFORE any instance: routes A / B / C THREE-WAY BYTE-IDENTICAL (n=9: 224
one-points, SHA256 2c9cb715231497caa93e484feef4b930f9df51de6c78c1198ecac6d4d4660407; n=11: 962 one-points, SHA256
11488a332313e4554134cfb4c8e9440b99c094e3431eecb2c146b47e306d3398). F-A7 not fired.

Scope line: THIS ROW IS A VERIFICATION ROW ON THE PREDICATE'S IDENTITY AT THE TESTED WIDTHS ONLY (9/11): it
settles which Lean definition the new instances consume. NOT a new predicate, NOT an amendment of any banked row,
NOT a P=NP or P!=NP claim, NOT an all-N statement. Circle.

**ROW CONT-4 (LOOP-2, THE CONSUMPTION ROW AT 9/11, LANDED):** THE CONSUMPTION ROW'S COVERAGE EXTENDS TO FIVE CERT
ROWS. Module WDConsumption.lean extended in place (the one permitted .lean; Run 1220's landed content
byte-preserved): the new headline instances WDL1Cert satOfBits 9 10 and WDL1Cert satOfBits 11 21, every clause
closed by decide in the kernel against satOfBits; the exactness faces check9full_true (all 512 inputs) and
check11full_true (all 2048 inputs) decided fresh from the banked COLLAPSE covers (n=9 sparse s=10; n=11 sparse
s=21; transcriptions re-checked Python-side over all inputs, 0 errors, BEFORE the decide); the demand faces
row9_demand (2*10 - 1 = 19 <= demandRow 10 = 19) and row11_demand (2*21 - 1 = 41 <= demandRow 21 = 41), each
end-to-end (certificate -> minDNF >= k -> exactness -> minDNF = s -> demand = 2s - 1). THE BUILD: 1 lake
invocation on the pinned toolchain leanprover/lean4:v4.36.0, FIRST-INVOCATION 0 errors, "Build completed
successfully (6377 jobs)". THE AUDIT: all 32 audited theorems at [propext, Quot.sound] or cleaner
(check8full_true / check9full_true / check11full_true at [propext] alone); NO sorryAx; NO Classical.choice. THE
OLEAN: verified, 2,738,488 bytes.

Scope line: THIS ROW IS A BUILD ROW ON THE CERTIFICATE'S CONSUMPTION FACE AT THE TESTED CERTIFICATE FORM ONLY:
rows 9/11, per-width scope, per-instance predicate (the corridor's SAT_n), lower bounds on minDNF at the tested
certificate form. Never an all-N statement, never a circuit-hardness lower bound, NOT a P=NP or P!=NP claim, NOT
an impossibility claim of any kind. The exactness face at n in {6, 12, 14} stays un-faced (named, priced; at 12/14
the exact minDNF itself is unbanked in the record). Falsifiers: F-A6 (not fired), F-A7 (not fired). T7 stays
PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW CONT-5 (THE NEXT MOVE):** the priced queue, in the main session's order: (1) the sharpening loops RE-FIRE
above 30 (n=12) / 35 (n=14), one well-formed loop each [does the packing exceed the new bound?]; (2) the
consumption row at n = 12 / 14 stays UN-FACED until a banked exact minDNF exists at those widths (the demand face
cannot close end-to-end without an attained exact minimum; named, priced, not silently short); (3) n=6's sterms
face (a 2-term DNF; trivial, priced); (4) the T7 contact gate [priced, NEVER ATTEMPTED]; (5) the falsifier-bearing
measurements [the 24 census; the w22 exact census]. THE ORDER IS THE MAIN SESSION'S OFFICE, not this pass's.

## 7. THE UNKNOWNS NAMED AND THE CLOSURE SEARCHED

The unknowns: (1) the packing ABOVE 30 at n=12 and ABOVE 35 at n=14 (the re-fire loops, priced, one well-formed
question each); (2) the consumption row at n=6 (the sterms face, trivial) and at n=12/14 (UN-FACED: no banked
exact minDNF at those widths - a different fact from unreachable-at-budget, Fig 8 :40-43); (3) T7's landing (the
one promotion; the all-N face); (4) the 24 census and the w22 exact census (the falsifier-bearing measurements,
unfired); (5) the demand side's find/check ratio (P7) and the fractional-rung face (P6), both priced beside,
untouched; (6) the certificate's compression face (priced open); (7) the terms-to-bits exchange rate (carried
unchanged, a gap for Isaiah).

The closure searched: the canonical corpus in full (instructions.txt, WATSON_Custom_GPT.md, THE_FORMULA.md,
FIGURES_TEXT.md all 15 figures + Operators + Symbols, TRAPPINGS.md, LOCAL_PRACTICE.md, CANDIDATES.md); the
governing rows (watson_track_a.md / Run 1220 in full, watson_wdl1_lean.md / Run 1178 in full); the ladder bank
(measure_ladder_691113_rungs.jsonl, the COLLAPSE covers at 9/11 read and transcribed); the banked certificates
(p5_reach_out.json, track_a_floorprobe_out.json); the probe instruments (track_a_floor_probe.py,
track_a_bytegate.py, p5_reach_probe.py, run177_toy_witness.py, wf_v3_attempt.py); the Lean closure grepped for
dnf9/dnf11/sterms faces (absent; the gap this pass fills). No world leg opened: the question is record-internal;
re-fetching would duplicate the same evidence pool (Fig 8 :49-50).

Disciplines held: the pre-registration frozen before any compute or build (C2); SEARCHED asked first (A3); never
average (A4); nothing self-scores (A5) - the kernel's audit, the byte gate and the banked parse are the grounds;
the mode stated (A7); one well-formed question per loop, LOOP-1 adjudicated before LOOP-2 fired; every row carries
the scope line; the Lean lane free [this pass is the 1, serial, never above 1 concurrent]; byte-level patches,
BOMs stripped and verified; imports first; diagnostics-first; the OLEAN verification per build;
maxRecDepth/maxHeartbeats pinned on the decide-heavy module; no existing watson_* file edited other than this
append; no existing .lean file edited other than WDConsumption.lean's in-place extension;
TETHER_VPVNP_TRANSFER_RECORD.md NOT written; unique logs track_a_cont_*.log in Temp\opencode; no em-dashes in this
document's own prose (verbatim quotes preserved as found). NO P=NP OR P!=NP CLAIM ANYWHERE. No all-N statement.
T7 never attempted. P VS NP: OPEN. Circle.

---

# TRACK-A RE-FIRE - THE RE-FIRE FIRES: TIGHT AT n=12 (THE PACKING LANE CLOSES AT 30, EXHAUSTIVELY) AND SHARPENS AT n=14 (DEMAND >= 71 VIA THE 36-PACKING) (the priced re-fire LOOP-1 named in Run 1221's continuation)

Date: 2026-12-11. One subagent pass, one well-formed loop (the re-fire), per-width readings. Files:
scripts/track_a_refire.py (new), scripts/track_a_refire_control.py (new, the positive control), the pre-registration
track_a_refire_prereg_20261211.log (Temp opencode, frozen BEFORE any compute), this APPEND (Run 1220 + Run 1221's
continuation content above untouched), track_a_refire_out.json (Temp opencode, new). NO Lean invocation of any kind
(the lane stays FREE; the floors' sharpening readings are Python-side measurements under the kernel-checked clause,
the same shape as Runs 1220/1221's sharpenings; the consumption row at 12/14 stays un-faced exactly as Run 1221 left
it, and the 36-packing does not change that: no banked exact minDNF exists at those widths). The instrument REUSED,
never reimplemented: track_a_cont_sharpen.py's banked-encoding exec, census gate, ftab byte-equality gate, p5
adjacency caches, WD-C1 verifier and B&B decision search, all verbatim. TETHER_VPVNP_TRANSFER_RECORD.md NOT written
(the main session stamps). No existing watson_* file edited other than this append. No .lean file touched.

Mode: **grounded** (A7). The banked rows settle the targets; the banked parse is the ground for WD-C1; the exact
adjacency is the ground for the search; the B&B's completion is the ground for the exhaustion reading (and its
positive control is the ground for the reading's soundness). Nothing in this pass scores itself.

## THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12)

Run 1358 carried the maintainer rename across the doc-side banks: the named-gap rows routed to "Isaiah" (the person-name) re-route to "THE GROUND MAINTAINER" (the office). THE GROUNDING: the relationship-relative law - roles bind to offices, not people; the occupant's operation is delegated to the loop (Run 1055/1336); Seat 3's holds include external contact (people, literature, instruments outside the arrangement entirely). THE MAPPING: every routing row in this file that hands a named gap, a decision, a loop or a mint to "Isaiah" (the person) now reads as handed to THE GROUND MAINTAINER (the office) - e.g. "a gap for Isaiah" -> "a gap for THE GROUND MAINTAINER"; "goes to Isaiah" -> "goes to THE GROUND MAINTAINER"; "Isaiah's loop" -> "the Ground Maintainer's loop". THE KEEPS (verbatim, untouched): the person's name as author-provenance (Isaiah Nwukor, the isaiah_nwukor citations, the github.com/IsaiahN and medium.com/@IsaiahNwukor handles); the quoted historical rows (the record's rows and past runs' text quoted verbatim); the external-tool rules quoted from the fetched conform corpus. THE COUNT: 5 routing sites in this file re-route by this row (the sites stay verbatim; the row is the correction). 0 in-place edits; no history row's text altered - the corrections are this dated row. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## 0. THE QUESTION (one, well-formed)

THE PRICED RE-FIRE (Run 1221's continuation named it LOOP-1): DO PACKINGS ABOVE 30 EXIST AT n=12 [demand(12) > 59]
AND ABOVE 35 EXIST AT n=14 [demand(14) > 69], exhibited and WD-C1-verified through the banked parse, with the
search's exhaustion face honest at whatever grade the loop reaches?

Effect terms: at n=12 the answer decides whether the floor 59 sharpens again or the packing lane's sharpening face
CLOSES (with the exhaustion's grade named); at n=14 it decides whether 69 sharpens to 2k-1 for a new verified k.
Cost of a wrong reading: a floor sharpened without a verified packing would re-price the demand lane's reach; an
exhaustion claimed at a grade the moves cannot support (F-A9) would close a lane that is open. Undoable: the floors
are measurement readings, re-readable; the exhaustion face is named per move-set, so a wider move-set re-opens it.

## 1. SEARCHED (A3, first)

- THE LANE: 0 lean/lake processes at this pass's start and at its end (no Lean invocation priced). THE LANE FREE.
- The sharpen script's current search form (track_a_cont_sharpen.py, REUSED verbatim): V0 single-vertex extension
  probes on the banked clique; greedy V1 (max-deg) / V2 (max-rich) / V3 (min-index) full sweeps with early stop at
  target; V4 128 random restarts (seed 1171); the exact B&B color-class decision search (node budget 2e6, deadline
  600 s per row). In the last fire the targets were 30/35 and greedy reached them with early stop; the exact B&B was
  NEVER needed and never ran. V0's extension form: the common neighborhood of the exhibited clique, one vertex.
- THE 30-PACKING'S BANKED STRUCTURE (track_a_cont_sharpen_out.json, n=12): 30 points, 435 pair witnesses, WD-C1
  PASS, v0_extension_candidates = 0. WHAT BLOCKS SINGLE-VERTEX EXTENSION AT n=12: the certified 30-clique's common
  neighborhood is EMPTY; no vertex of the 1957 one-points is adjacent to all 30. V0 is exhausted at the certified
  clique.
- THE 35-PACKING'S BANKED STRUCTURE (n=14): 35 points, 595 pair witnesses, WD-C1 PASS, reached by ONE vertex on the
  banked 34-clique (which had 3090 single-vertex candidates). Whether the 35-clique ITSELF has single-vertex
  extensions was UNTESTED in the bank; this pass tests it first (it does: 1222 candidates, section 3).
- MULTI-VERTEX RECONSTRUCTION: NOT priced or run in any prior pass (Runs 1220, 1221's continuation). It is the
  priced move-set extension the re-fire's discipline names; this pass fires it ONLY on the single-vertex moves'
  exhaustion (it did exhaust at n=12: M1 0 candidates, M2/M3 below).
- No packing above 30 (n=12) / 35 (n=14) is banked anywhere in the record: p5 tops out at 28/33 (ATTAINED rows);
  floor probe 29/34; cont sharpen 30/35 (certified, WD-C1 PASS). SEARCHED verdict: the absence is a banked SEARCHED
  result, not a proof of absence (Fig 8 :39) - which is exactly what this pass's exhaustive grade then converts, at
  n=12 only, into a completed exhaustion reading.
- The p5 caches reused: p5_reach_adjcache_n12.npz (P = 1957) / n14.npz (P = 8124), both matching the census gates
  (1957 / 8124; the reproduction gates GREEN, byte-equal to wf_v3_attempt.ftab_for at both widths).

## 2. THE PRE-REGISTRATION (C2, frozen BEFORE any compute)

Frozen verbatim in track_a_refire_prereg_20261211.log before the first script ran. The move-sets, in declared
escalation order: M1 V0 single-vertex probes on the CERTIFIED 30/35-cliques; M2 MR-1 drop-1 reconstruction (fired
only on M1's exhaustion: remove each vertex, seek a 2-vertex extension from the (k-1)-clique); M3 MR-2 drop-2
reconstruction (fired only on M2's exhaustion); M4 greedy V1/V2/V3 full sweeps WITHOUT early stop below 31/36;
M5 V4 128 restarts (seed 1171); M6 the exact B&B decision search, the ONLY move-set that can bank TIGHT-PROVEN.

The falsifiers, stated FIRST:
- [F-A8] a packing exhibited but NOT WD-C1-verified through the banked parse -> REFUSED; the exhibition without the
  from-scratch verification banks nothing.
- [F-A9] the search claims exhaustion at a grade the moves cannot support -> REFUSED; the exhaustion claim's grade
  NAMED PER MOVE-SET: M1/M2/M3 are exhaustive only over their own named neighborhoods (the certified clique's k-1
  and k-2 reconstructions), NOT over the whole space; M4 greedy exhaustion is NOT exhaustive exhaustion (a sweep
  that finds nothing is a SEARCHED result, never TIGHT-PROVEN); M5 is sampled; M6 is the only exhaustive grade and
  TIGHT-PROVEN banks only by M6 COMPLETING with no target-clique.

The branch table (frozen): (a) a packing above 30/35 is exhibited AND verified -> the floor SHARPENS (n=12 k=31 ->
61; n=14 k=36 -> 71), ONE re-fire remains priced; (b) no packing found at the attempted grade -> the floors STAND
at 59/69, the exhaustion's face NAMED PER MOVE-SET (what each move-set covered, what it could not); (c) the search
cost explodes -> PRICED-parked, the cost named (UNPROBED at the budget face, never silently short).

## 3. THE WORK (n=12 first, then n=14; each candidate exhibited AND verified before it counts)

### n=12: TIGHT-PROVEN AT THE EXHAUSTIVE GRADE (BRANCH b, THE STRONG FORM)

| move-set | what it covered | outcome |
|---|---|---|
| M1 (V0, single-vertex) | the certified 30-clique's common neighborhood | 0 candidates; EXHAUSTED (re-confirmed: what blocks the extension is the empty common neighborhood) |
| M2 (MR-1, drop-1) | all 30 drop-1 neighborhoods, 2-vertex extension sought in each | no verified reconstruction above 30; EXHAUSTED (0.0 s) |
| M3 (MR-2, drop-2) | all 435 drop-2 neighborhoods | found a second 30-clique (drop-2 at (0,1)); SAME GRADE, not above 30; exhausted for the target |
| M4 (greedy V1/V2/V3) / M5 (V4) | not fired (M3 found at grade) | subsumed by M6: a completed exhaustive search dominates any greedy/restart find; the controls (REFIRE-3) show the instrument finds what exists |
| M6 (the exact B&B) | the whole graph: all 1957 one-points, node budget 2e6, deadline 600 s | COMPLETED (nodes = 15) with NO 31-clique: the max packing at n=12 is exactly 30 |

THE EXHAUSTION FACE PER MOVE-SET (F-A9's named grades, banked): M1/M2/M3 exhaustive over their own named
neighborhoods only; M4 a NON-EXHAUSTIVE grade (skipped; any find would have been dominated by M6); M5 a SAMPLED
grade (skipped, same reason); M6 the ONLY exhaustive grade and it COMPLETED. The TIGHT-PROVEN reading rests on M6
alone, with the positive control (section 4) as its soundness face. Reading: minDNF(SAT_12) >= 30 via the certified
30-packing under WD-L1's kernel-checked clause, hence demand(12) >= 2*30 - 1 = 59, STANDING with margin 0 AT THE
PACKING GRADE: the packing lane's sharpening face at n=12 is CLOSED (no packing above 30 exists, exhaustively).
NOT claimed: minDNF(SAT_12) = 30 exactly (the exactness face; no banked 30-term cover at n=12 exists in the
record, so demand(12) = 59 exactly is NOT claimed either).

### n=14: EXCEEDS AT M1 (BRANCH a)

| move-set | what it covered | outcome |
|---|---|---|
| M1 (V0, single-vertex) | the certified 35-clique's common neighborhood | 1222 candidates; the FIRST candidate extends the clique to 36 points |
| M2-M5 | not fired (a packing found at M1) | priced beside, not needed |
| M6 | not fired | the re-fire above 36 is the next loop's face, priced |

THE VERIFICATION (before it counted): the 36-packing verified WD-C1 from scratch through the banked parse
(parse_prefix + satisfiable exec'd verbatim): 36 points, 630 pair witnesses, 666 calls + 8820 bit-test words.
PASS. F-A8 NOT fired. Reading: minDNF(SAT_14) >= 36, hence demand(14) >= 2*36 - 1 = 71: THE FLOOR ROW SHARPENS from
>= 69 to >= 71. The sharpening above 36 is the re-fire's own named residual: ONE re-fire remains priced (above 36
at n=14), NOT fired here (one well-formed question per loop).

## 4. THE ADJUDICATION

- n=12: TIGHT-PROVEN at the exhaustive grade. Branch (b) in its strong form: not merely "no packing found" but "no
  packing exists", by M6's completed search. The floor STANDS at >= 59 with margin 0 at the packing grade; the
  exhaustion face is named per move-set above.
- n=14: EXCEEDS-EXHIBITED. Branch (a): the floor SHARPENS to >= 71; one re-fire remains priced.
- The falsifiers: F-A8 NOT fired (both candidates that counted were verified from scratch before banking; no
  refused exhibitions anywhere: refusals = [] at both widths). F-A9 NOT fired (the exhaustion claim at n=12 stands
  at the exhaustive grade M6; no exhaustion was claimed from M1-M5 anywhere; the face table names each grade).
- Branch (c) never fired: the whole re-fire cost 1.3 s (the caches and the certified cliques were the head
  starts).
- THE POSITIVE CONTROL (the TIGHT-PROVEN reading's soundness face, banked as REFIRE-3): the SAME B&B instrument,
  asked for what exists, finds it and completes: at n=12 size 30 (34 nodes, completed, a genuine clique in the
  exact adjacency), at n=14 size 35 (36 nodes, completed, genuine). So the completed no-find at 31 (n=12) is an
  exhaustion reading, not an instrument bug. Control cost: 24.6 s. Log: track_a_refire_control_*.log.
- No falsifier fired, no branch unpriced, no claim beyond what the verifications paid for.

## 5. THE ALL-FIGURES COMPLIANCE TABLE (all 15, simultaneously)

| figure | governing line (verbatim, FIGURES_TEXT.md) | how this pass upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The readings are per object and per width: the n=12 exhaustion, the n=14 36-packing, each move-set's face separate. UPHELD |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | No averaging: the two widths' statuses, costs and readings kept separate; the move-set faces never pooled (A4). UPHELD |
| Fig 1 | :23 "The ground enters as the only metric." | The grounds named per claim: the banked parse (WD-C1), the exact adjacency (the search), M6's completion (the exhaustion), the positive control (the instrument's soundness). Nothing self-scores (A5). UPHELD |
| Fig 1 | :25-26 "coverage, and compression achieved ... They are frame-internal. A frame cannot score itself with a quantity it also produces." | The falsifiers and branch tables were frozen BEFORE any compute (C2); the parse, the adjacency and the completed search decided, not this pass's confidence. UPHELD |
| Fig 1 | :28 "The gap is measured per object, not per step." | One object per width; each move-set's coverage named separately. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The certified packings, the census gates and the caches were settled before the search; the B&B's completion did not move when this pass pushed on it (the control re-ran it from scratch). UPHELD |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | The find side (M1-M5) and the decide side (M6, exhaustive) are different instruments; the verification (through the banked parse) is independent of the search that produced the candidate. UPHELD |
| Fig 2 | :33 "The anchor must not update." | Run 1220 and Run 1221's landed rows stand unchanged; this pass instantiates the priced re-fire, it amends nothing. UPHELD |
| Fig 2 | :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you." | The n=12 reading was triangulated three ways (the certified packing's own WD-C1 re-check, the greedy face skipped in favor of the exhaustive one, the positive control), not argued into TIGHT-PROVEN. UPHELD |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The pools counted honestly: M1-M3 share the certified clique and the exact adjacency (one pool, named); M6 shares the adjacency but is a different instrument class (exhaustive); the positive control is the same instrument run at a find-grade (its office is soundness, not corroboration). UPHELD |
| Fig 2 | :41 "efficient for a convention: agreement about a shared meaning is the product, not a corruption of it" | The record's declared vocabulary (the run177 encoding, the meet subcube, the demand registration, the k-packing certificate form) reused as declared. UPHELD |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The costliest reading (TIGHT-PROVEN, a lane closure) got the strictest line: the exhaustive grade only, plus a positive control on the instrument itself. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | The pass works at the break (the unprobed above-30/35 face), not on landed links. UPHELD |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The escalation order held: M1 before M2 before M3 before M6; no move fired before its predecessor's exhaustion (n=12) or find (n=14). UPHELD |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | The break was named (Run 1221's priced residual); this pass reads AT it, per width. UPHELD |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The above-30 face now has an instrument that has looked at it to exhaustion (M6); the above-35 face has a verified find. UPHELD |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | Both readings are MEASURED (the completed search; the verified packing), not assumed. UPHELD |
| Fig 4 | :20-21 "Only the actors, the currency and the anchor change." | The method (the sharpen script's instrument class, the escalation discipline, the reading rules) crossed unchanged; only the targets (31/36) and the certified seeds changed. UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What came down: the p5 caches, the certified 30/35-cliques, the reading rules - head starts, not results. What crossed up: the named move-set face discipline. UPHELD |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | The re-fire's method (escalation, named exhaustion grades, the positive control) is reapplicable at the next width or grade; the 36-packing is its row's recording. UPHELD |
| Fig 4 | :24 "downward: something that makes the next search cheaper." | The head starts banked: the verified 36-clique (seed for the next re-fire), the closed packing lane at n=12, the per-move-set face discipline. UPHELD |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | The round trip: the re-fire named in Run 1221 brought down onto the banked tables; the gap (the exactness face unbanked at 12/14; the re-fire above 36) reported honestly. UPHELD |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The packing lane's closure at n=12 does NOT close the demand row: minDNF's exactness there is the coarser description's gap, named. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." | SUPPORT (Run 1221's own named residual), REACHABILITY (every move composes from the reused instrument and the banked caches), NOVELTY (the searched absence of any prior probe above 30/35). All three pass as a product. UPHELD |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | Not this pass's state; each guard named nonzero. UPHELD |
| Fig 5 | :42 "The acceptance test is a bargain, not a threshold." | 1.3 s of compute plus one control removes a named residual at two widths and closes one lane's sharpening face honestly. UPHELD |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | Claims neither everything (the exactness face at 12/14 stays open; the re-fire above 36 is priced) nor one occasion (the move-set discipline is width-generic). UPHELD |
| Fig 5 | :48 "Its own output is never a measure of success." | The search's own finds are not the verdict; the from-scratch WD-C1 verification and M6's completion are. UPHELD |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over. Nothing leaves the library. What falls is the reach." | No refutation fired this pass (no falsifier fired); the n=12 sharpening-hope term's standing is what falls, by the record's own exhaustive grade, and that fall is the deliverable the discipline named. UPHELD |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM." | Done: the re-fire bound as an ordinary term with its falsifiers and branch table frozen before any compute (C2), refusable by the parse and the search like anything else. UPHELD |
| Fig 5 | :69-72 "settling is necessary for a term to be composed over, and it is not sufficient." | The rows are settled by the parse and the search; whether they compose over into the main session's built instrument stays that session's build decision. UPHELD |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | Every component composes from the reused instrument, the banked caches and the certified cliques; no atom imported (no world leg opened; the question is record-internal). UPHELD |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | Per-width scope at the tested grades; no all-N claim; the all-N face stays gated on T7. UPHELD |
| Fig 6 | :28 "Which makes reachability two questions, not one. The instruments are opposed." | INWARD: the record's own bank held the certified cliques, the caches and the instrument (the searched result). OUTWARD: not needed; the question closed SEARCHED-plus-INWARD. UPHELD |
| Fig 6 | :29 "inward: is our representation adequate to hold it?" | Yes: the packing question held inside the certificate form and the adjacency, at both widths, at every move-set's grade. UPHELD |
| Fig 6 | :30 "outward: does another frame already hold it? ... Cast it in effect terms." | Not needed this loop; the deliverable is stated in effect terms regardless (the closed lane, the sharpened floor, the named faces). UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The re-fire improves from the sharpen instrument already returning (it found 30/35 last fire); the control now prices its find-side too. UPHELD |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | The rows bank immutably; the n=14 floor's reach can still fall on a later falsifier; the n=12 lane closure can re-open only on a wider move-set (named). UPHELD |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | The rooms (the certified cliques, the greedy grade, the exhaustive grade, the parse) differ; the parse and the completed search voted. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | The handoff from Run 1221 changes the question's kind (the priced re-fire to a closed lane plus a sharpened floor) and matches the surfaced residual. UPHELD |
| Fig 7 | :37-39 "Progress per handoff has two factors." | Fidelity: the named residual carried verbatim into the pre-registration; pressure: the parse, the adjacency and the completed search decided every face. UPHELD |
| Fig 7 | :41 "And the pool it is drawn from must be unauthored." | The pool: the certified certificates, the p5 caches, the census gates, the reused instrument; none authored by this pass. UPHELD |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." | The search ran inside the record's closure (the banked tables and instrument); the n=12 completion is a visit-order result, not a new atom. UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | Honored at every non-exhaustive grade: M1-M5's no-find readings are SEARCHED results; the ONLY absence reading banked is M6's completed exhaustive search, and even that is scoped to the packing grade (the exactness face stays open). UPHELD |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | At n=12 the no-31-packing fact is exhaustive (neither underivable nor budget); at n=14 the above-36 face is unreachable-at-this-loop (M1's own find was one vertex; the re-fire is priced). Kept apart, each with its instruction. UPHELD |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone. ... that surplus is where imports live." | The surplus banked: the exhaustive grade composed with the certified cliques - neither alone converts the re-fire into a closed lane. UPHELD |
| Fig 8 | :49-50 "Two frames that overlap almost completely are one frame wearing two names." | Checked: the positive control is NOT the re-fire renamed; it is the find-side measurement the re-fire's no-find reading never ran. UPHELD |
| Fig 8 | :53 "Residual first, frame second." | Sections 0-2 describe the residual and freeze the branches before any compute. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | One well-formed loop, split per width at the readings; the n=12 closure and the n=14 sharpening are two facts, kept separate. UPHELD |
| Fig 9 | :27-28 "describe it before you go looking" | The pre-registration IS that description, frozen in the log before the first script. UPHELD |
| Fig 9 | :30 "your words are borrowed too, so describe the effect rather than the cause" | The deliverable is in effect terms: the closed lane, the sharpened floor, the named exhaustion grades, the next move. UPHELD |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Verdict: closed at 12, sharpened at 14; lookup: the record's own banks and instrument; narrowing: the main session's order. UPHELD |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The n=12 room is as sealed as this instrument class seals it: the exhaustive grade COMPLETED over the whole graph, with the control on the instrument. The exactness face and any wider move-set remain the named unsealed edges. UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The witnesses: the verified certificates, the completed search, the control; the filters: the frozen reading rules; no filter handed a row its verdict. UPHELD |
| Fig 10 | :24 "the ground does not decay, the channel does" | The banked rows and caches are the ground; this pass is the channel, stamped with its logs. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | WD-C1 cannot reconstruct the packing: it checks the k points and the C(k,2) pair conditions the certificate exhibits; producing the packing is the find side it never runs (the search ran it; the verifier refused to score its own finds unverified). UPHELD |
| Fig 10 | :43 "Soundness requires the checker to be unable to produce what it is checking." | The same face: the check costs (465 / 666 calls) are nowhere near the search's adjacency costs; the TIGHT-PROVEN face got the additional control because its checker and its searcher share the instrument class, and the control prices that shared face rather than letting it ride free. UPHELD |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world." | No new convention authored; the move-set names (M1-M6) are labels over the reused instrument's own structure, not new meanings. UPHELD |
| Fig 10 | :47 "a convention that decides an outcome has stopped being one" | No convention decides the outcome: the parse decided the verification, the adjacency decided the search, M6's completion decided the exhaustion. UPHELD |
| Fig 10 | :59 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | Declared: the programme profits from a sharpened floor and a closed lane; the frozen falsifiers and branch table bound the direction (C2); the parse and the completed search are the grounds. UPHELD |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on." | The rows bank either way (both branches were live when frozen); the stake survives. UPHELD |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | Every reading's provenance cited (the certified clique, the cache, the move-set, the control); the provenance is not the verdict - the completed search and the parse are. UPHELD |
| Fig 11 | :36 "Where nothing maintains anything, intelligence is a label applied afterwards ..." | NO LINE GOVERNS THIS QUANTITY: SILENT, RECORDED. |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone." | The pass's properties belong to the instruments and their grounds (the banked parse, the caches, the reused instrument), not to this pass. UPHELD |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated in section 7 (the files, the banks, the instrument, the controls). UPHELD |
| Fig 11 | :48 "You do not invent the list. You read it off the world." | The move-set list is read off the record's own instrument and the discipline's stated extension order; the residuals named. UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | No synthetic solve: the 36-packing is verified against the banked parse, not a harness built to pass it; the TIGHT-PROVEN reading is against the exact adjacency of the corridor's own truth table. UPHELD |
| Fig 11 | :73 "the habitat is where actors come from and it updates; the ground is what settles, and it does not." | The record updates (this pass lands today); the banked rows settled and do not move here. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information." | Each row carries the quadruple (statement, instrument, cost, falsifier); a bare "closed" or "sharpened" would record half of itself. UPHELD |
| Fig 12 | :44 "the arrangement is priced or it is free" | The arrangement (per move-set: grade, coverage, cost) is priced in the face table; nothing rides free. UPHELD |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... not recoverable from the operands." | The typed relations declared: which certified clique feeds which move-set, which grade can bank which status. UPHELD |
| Fig 12 | :94 "The arrangement is the substance." | The substance is the named exhaustion face per move-set with the control, not the bare statuses. UPHELD |
| Fig 12 | :103-104 "Composition is recursive, and the level decides what is irreducible." | At this level the certified cliques, the caches and the instrument are settled atoms; the re-fire composes over them. UPHELD |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | The route named: the lane closed at 12, the floor sharpened at 14, the re-fire above 36 priced, the exactness face named. UPHELD |
| Fig 12 | :112 "A plan is a sequence. A goal is a comparison. Progress is a subtraction. A refutation is a negation, and that one is not a bond." | The goal is a comparison (k against the target; 2k-1 against the demand); the negation face is the refusal discipline (a candidate counts only verified; the lane closure refuses further sharpening claims). UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Held apart: the rows' BITS (the certificates in track_a_refire_out.json), the search's ACTIONS (1.3 s), the control's ACTIONS (24.6 s), the Lean lane's ACTIONS (0 invocations). Never summed (A4). UPHELD |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | The readings stay in separate fields of track_a_refire_out.json. UPHELD |
| Fig 12 | :139-140 "Without a unary operator a system can write what a situation contains, what follows what, and how far along it is -- and it cannot write that any of those is false. A vocabulary that cannot refuse can only accumulate." | The negation written: the n=12 row refuses any further packing-lane sharpening claim at 59 (the exhaustive grade); the pass asserts NO attainment beyond what the verifications paid for (no exact minDNF claim anywhere). UPHELD |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence." | The pools kept distinct: the find grade (M1-M3, the certified clique's neighborhoods), the exhaustive grade (M6, the whole graph), the control (the instrument's find side); each named, none doubled. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | The re-fire is an arrangement over the closed set of landed instruments and banked objects; no seventh member claimed. UPHELD |
| Fig 13 | :116-118 "Six members, and no amount of arranging produces a seventh ... So a frame can search without end and still not arrive: infinite effort inside a finite reach." | The n=12 lane closure is the finite reach made explicit: no arrangement of the certified clique's neighborhood moves yields a 31st point, and the exhaustive grade says the reach itself ends at 30 for this certificate form. UPHELD |
| Fig 13 | :128-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | The derivation chain (Run 1221's certified packings -> the seeds; the p5 caches -> the adjacency; the sharpen instrument -> the moves; the parse -> WD-C1) is carried in the rows; it is the row. UPHELD |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence." | The pass reports exactly what it lacks: the exact minDNF at 12/14 (unbanked), the re-fire above 36 (priced), the exactness faces (the ladder's office) - named, not filled. UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | No new operator claim; the proof's bonds are conjunction over the certificate clauses, comparison (k against the target; 2k-1 against the demand), and the negation that carries the refusals. UPHELD |
| Operators | :64-65 "|phi| = (k+1) · log₂(|atoms|+1) + (k−1) · log₂(|bonds|)" | No bit-face claim made; the declared currency stays TERMS (the certificates' point/pair counts). UPHELD |
| Operators | :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | The operating line: the drop moves are subtractions (k-1, k-2 from the certified clique) and the lane closure is the record's refusal of the sharpening claim at n=12. UPHELD |
| Symbols | :37-39 R "the residual ... it is always a slice: what cannot be perceived yet is residual and simply cannot be read." | The exact minDNF at 12/14 and the above-36 face are the slice this pass cannot read; named as residual (priced follow-ons), not solved. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | The grounds named per claim: the banked parse (WD-C1), the exact adjacency (the search), M6's completion (the exhaustion), the control (the instrument's soundness). UPHELD |

No figure line governs which drop-grade the multi-vertex reconstruction stops at beyond the discipline's own
pricing: M3 (drop-2) was the priced extension named in the pre-registration; drop-3 and wider are named as
beyond-grade, unfired, and unnecessary at n=12 (M6's completion dominates them).

## 6. THE ROWS

**ROW REFIRE-1 (n=12, TIGHT-PROVEN AT THE EXHAUSTIVE GRADE):** THE PACKING LANE'S SHARPENING FACE AT n=12 IS
CLOSED. M1: the certified 30-clique has 0 single-vertex extensions (V0 exhausted, re-confirmed). M2: drop-1
reconstruction over all 30 neighborhoods: no verified 31. M3: drop-2 over all 435 pairs: a second 30-clique found
(same grade), no 31. M6: the exact B&B decision search COMPLETED (nodes = 15, node budget 2e6, deadline 600 s) with
NO 31-clique over all 1957 one-points: the max k-packing at n=12 is exactly 30. Reading: minDNF(SAT_12) >= 30 via
the certified 30-packing under WD-L1's kernel-checked clause; demand(12) >= 2*30 - 1 = 59 STANDS with margin 0 AT
THE PACKING GRADE. The positive control (ROW REFIRE-3) prices the instrument's find side, so the completed no-find
is an exhaustion reading, not an instrument bug. Cost: under 1 s.

Scope line: THIS ROW IS AN EXHAUSTION ROW ON THE BANKED TRUTH TABLE AT n = 12 ONLY, AT THE k-PACKING CERTIFICATE
GRADE, AT THE REUSED INSTRUMENT'S MOVE-SETS (named per move-set in the face table). It proves NO packing above 30
exists under that certificate form and instrument; it does NOT prove minDNF(SAT_12) = 30 (the exactness face; no
banked 30-term cover exists at n=12), does NOT prove demand(12) = 59 exactly, is NOT an all-N statement, never a
circuit-hardness lower bound, NOT a P=NP or P!=NP claim, NOT an impossibility claim about the demand. The
exactness face at 12/14 stays the ladder's office. A wider move-set (a different certificate form or a multi-vertex
search beyond drop-2 at the find grade) re-opens nothing here that M6's completion does not already cover at this
grade. T7 stays PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW REFIRE-2 (n=14, EXCEEDS):** THE FLOOR SHARPENS TO >= 71. A 36-packing is exhibited at M1 (single-vertex
extension of the certified 35-clique, which itself has 1222 single-vertex extension candidates, first tested this
pass) and WD-C1-verified from scratch through the banked parse BEFORE it counted (36 points, 630 pair witnesses,
666 calls + 8820 bit-test words): minDNF(SAT_14) >= 36, hence demand(14) >= 2*36 - 1 = 71: the floor row SHARPENS
from >= 69 to >= 71. M2-M6 not fired (a packing found at M1). Cost: ~0.4 s for the row.

Scope line: THIS ROW IS A MEASUREMENT ROW ON THE BANKED TRUTH TABLE AT n = 14 ONLY: the sharpened floor is a
measurement reading under WD-L1's kernel-checked clause, never an all-N statement, never a circuit-hardness lower
bound, NOT a P=NP or P!=NP claim, NOT an impossibility claim. The exactness face at 14 stays un-faced (no banked
exact minDNF). The packing ABOVE 36 is the re-fire's own named residual: ONE re-fire remains priced, NOT fired.
Falsifier: F-A8 (not fired). T7 stays PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW REFIRE-3 (THE POSITIVE CONTROL):** the B&B decision search's find side is priced, so its no-find side can
bank: asked for a 30-clique at n=12 the SAME instrument finds one and COMPLETES (34 nodes, a genuine clique in the
exact adjacency); asked for a 35-clique at n=14 it finds one and COMPLETES (36 nodes, genuine). The completed
no-find at 31 (n=12) therefore reads as exhaustion, not as an instrument bug. The control travels with every future
TIGHT-PROVEN reading from this instrument. Cost: 24.6 s. Log: track_a_refire_control_*.log.

Scope line: THIS ROW IS AN INSTRUMENT-SOUNDNESS ROW ON THE REUSED B&B AT n = 12 AND 14 ONLY, at the find grades 30
/ 35. It prices the instrument, it decides nothing about the demand. NOT a P=NP or P!=NP claim. Circle.

**ROW REFIRE-4 (THE EXHAUSTION FACE PER MOVE-SET):** the F-A9 discipline's deliverable, banked: at n=12 the
exhaustion claim's grade is M6 (the only exhaustive move-set; COMPLETED at 15 nodes) and M1/M2/M3 are exhaustive
only over their own named neighborhoods (the certified clique's common neighborhood, the 30 drop-1 neighborhoods,
the 435 drop-2 neighborhoods); M4's greedy exhaustion is NOT exhaustive exhaustion (a sweep that finds nothing is a
SEARCHED result, never TIGHT-PROVEN) and was skipped anyway on M3's find-at-grade, subsumed by M6; M5 is sampled.
At n=14 NO exhaustion claim is made anywhere (the re-fire found at M1; M6 never fired). The face table (section 3)
is the row.

Scope line: THIS ROW IS A NAMING ROW ON THE MOVE-SETS' GRADES ONLY: it prices what each move-set covered and what
it could not, so no later reading can mistake a greedy or sampled no-find for an exhaustive one. NOT a P=NP or
P!=NP claim. Circle.

**ROW REFIRE-5 (THE NEXT MOVE):** the priced queue, in the main session's order: (1) the re-fire above 36 at n=14
[one well-formed loop: does the packing exceed 36? the 36-clique's own single-vertex face and the escalation
thereafter are the instrument; the 1222 candidates of the 35-clique say the neighborhood structure at 14 is still
loose]; (2) at n=12 the packing lane's sharpening face is CLOSED (ROW REFIRE-1); the only routes left on the n=12
demand row are the exactness face (a banked 30-term cover would attain demand(12) = 59 exactly; a larger exact
minimum would move the row; both are the ladder's office, priced, NOT this lane's) and the consumption row at 12
(stays un-faced until a banked exact minDNF exists); (3) the consumption row at n = 12 / 14 stays UN-FACED until a
banked exact minDNF exists at those widths (the demand face cannot close end-to-end without an attained exact
minimum; named, priced, not silently short); (4) n=6's sterms face (a 2-term DNF; trivial, priced); (5) the T7
contact gate [priced, NEVER ATTEMPTED]; (6) the falsifier-bearing measurements [the 24 census; the w22 exact
census]. THE ORDER IS THE MAIN SESSION'S OFFICE, not this pass's.

## 7. THE UNKNOWNS NAMED AND THE CLOSURE SEARCHED

The unknowns: (1) the packing ABOVE 36 at n=14 (the re-fire loop, priced, one well-formed question; M1's own find
and the 1222-candidate neighborhood suggest the grade is reachable, which is exactly why it stays a question and
not a hope); (2) the exact minDNF at n=12 and n=14 (unbanked in the record; at n=12 the packing lane's closure
makes a 31-packing unavailable as a lower-bound route, so the exactness face is the only route to move the demand
row there; both are the ladder's office); (3) the consumption row at n=6 (the sterms face, trivial) and at n=12/14
(UN-FACED); (4) whether a certificate form OTHER than the k-packing packing lane can sharpen the n=12 demand above
59 (unasked, unpriced here; the row's closure is scoped to this certificate form and instrument, named); (5) T7's
landing (the one promotion; the all-N face); (6) the 24 census and the w22 exact census (the falsifier-bearing
measurements, unfired); (7) the demand side's find/check ratio (P7) and the fractional-rung face (P6), both priced
beside, untouched; (8) the certificate's compression face (priced open); (9) the terms-to-bits exchange rate
(carried unchanged, a gap for Isaiah).

The closure searched: the canonical corpus in full (instructions.txt, WATSON_Custom_GPT.md, THE_FORMULA.md,
FIGURES_TEXT.md all 15 figures + Operators + Symbols, TRAPPINGS.md, LOCAL_PRACTICE.md, CANDIDATES.md); the
governing rows (watson_track_a.md / Run 1220 + Run 1221's continuation in full); the banked outputs
(track_a_cont_sharpen_out.json, track_a_floorprobe_out.json, p5_reach_out.json: no packing above 30/35 banked
anywhere; the 30-clique's empty common neighborhood read off the bank); the reused instrument
(track_a_cont_sharpen.py in full, its verifier and B&B reused verbatim); the p5 caches (both widths, P-matched);
the lane state (0 lean/lake processes). No world leg opened: the question is record-internal; re-fetching would
duplicate the same evidence pool (Fig 8 :49-50).

Disciplines held: the pre-registration frozen before any compute (C2); SEARCHED asked first (A3); never average
(A4); nothing self-scores (A5) - the banked parse, the exact adjacency, M6's completion and the positive control
are the grounds; the mode stated (A7); one well-formed question per loop (the re-fire), split per width at the
readings; direction checked (C2: the falsifiers and branch table frozen first); every row carries the scope line;
the Lean lane untouched [0 invocations; the lane stays FREE]; no existing watson_* file edited other than this
append; no .lean file touched; TETHER_VPVNP_TRANSFER_RECORD.md NOT written; unique logs track_a_refire_*.log in
Temp\opencode; no em-dashes in this document's own prose (verbatim quotes preserved as found). NO P=NP OR P!=NP
CLAIM ANYWHERE. No all-N statement. T7 never attempted. P VS NP: OPEN. Circle.

---

# TRACK-A RE-FIRE-2 - THE LAST PRICED RE-FIRE IN THE n=14 CHAIN FIRES: THE FLOOR SHARPENS AGAIN (DEMAND >= 73 VIA THE 37-PACKING, VERIFIED) (the follow-up pass to the re-fire above)

Date: 2026-12-11. One subagent pass, one well-formed loop (the last priced re-fire in the n=14 chain). Files:
scripts/track_a_refire2.py (new), the pre-registration track_a_refire2_prereg_20261211.log (Temp opencode, frozen
BEFORE any compute), this APPEND (Run 1220 + both prior appends' content above untouched), track_a_refire2_out.json
(Temp opencode, new). NO Lean invocation of any kind (the lane stays FREE; the sharpening reading is a Python-side
measurement under the kernel-checked clause, the same shape as the re-fire's readings). The instrument REUSED,
never reimplemented: track_a_refire.py's structure verbatim (the banked encoding exec'd, the census gate, the ftab
byte-equality gate, the p5 adjacency cache n14, the WD-C1 verifier, the B&B), narrowed to n=14; the one declared
extension: M1 iterates the V0 candidates (each verified BEFORE it counts) instead of probing only the first. The
positive control NOT fired (no TIGHT-PROVEN reading is banked in this pass; the control prices the exhaustion
reading, and no exhaustion reading was made - its face is named in the adjudication). TETHER_VPVNP_TRANSFER_RECORD.md
NOT written (the main session stamps). No existing watson_* file edited other than this append. No .lean file touched.

Mode: **grounded** (A7). The banked rows settle the targets; the banked parse is the ground for WD-C1; the exact
adjacency is the ground for the search. Nothing in this pass scores itself.

## 0. THE QUESTION (one, well-formed)

THE LAST PRICED RE-FIRE IN THE n=14 CHAIN: DO PACKINGS ABOVE 36 EXIST AT n=14 [demand(14) > 71] - exhibited and
WD-C1-verified through the banked parse, with the loop adjudicated to its honest terminal face: SHARPENED (a k >= 37
packing verifies), TIGHT-PROVEN (the exact B&B COMPLETES with no 37-clique, the n=14 packing lane CLOSES per the
n=12 precedent), or PRICED-PARKED (the B&B cost explodes, the node count named, UNPROBED).

Effect terms: the answer decides whether the floor row demand(14) >= 71 sharpens again (to >= 2k-1 for a new
verified k) or the packing lane's sharpening face at n=14 closes. Cost of a wrong reading: a floor sharpened
without a verified packing would re-price the demand lane's reach; an exhaustion claimed at a grade the moves
cannot support (F-A9) would close a lane that is open. Undoable: the floors are measurement readings, re-readable;
the exhaustion face is named per move-set, so a wider move-set re-opens it.

## 1. SEARCHED (A3, first)

- THE LANE: 0 lean/lake processes at this pass's start and at its end (no Lean invocation priced). THE LANE FREE.
- THE BANKED 36-PACKING (track_a_refire_out.json rows[n=14]): cert_X (36 points), 630 pair witnesses, WD-C1 PASS
  from scratch (666 calls + 8820 bit-test words). It is the seed. Its own common neighborhood was UNTESTED in the
  bank (the re-fire found it at M1 on the 35-clique and never re-probed the 36-clique's own face).
- THE 1222-CANDIDATE FACE: the certified 35-clique had 1222 single-vertex extension candidates; the re-fire's
  named reading was "the neighborhood structure at 14 is still loose, which is exactly why it stays a question and
  not a hope". That looseness is what this pass measured at the 36-grade.
- No packing above 36 is banked anywhere in the record (p5 tops at 33; floor probe 34; cont sharpen 35; refire 36).
  SEARCHED verdict: the absence is a banked SEARCHED result, not a proof of absence (Fig 8 :39) - which is what
  this pass's verified find then converts into a sharpened floor.
- The instrument's banked form (track_a_refire.py, REUSED verbatim): M1 V0 single-vertex probes on the certified
  clique (the re-fire probed only the first candidate); M2 MR-1 drop-1; M3 MR-2 drop-2; M4 greedy V1/V2/V3 without
  early stop; M5 V4 128 restarts (seed 1171); M6 the exact B&B decision search (node budget 2e6, deadline 600 s),
  the ONLY move-set that can bank TIGHT-PROVEN. The refire's M1 stopped at the first candidate (which verified);
  this pass declares the iteration face in the pre-registration and iterates candidates until one verifies.

## 2. THE PRE-REGISTRATION (C2, frozen BEFORE any compute)

Frozen verbatim in track_a_refire2_prereg_20261211.log before the first script ran. The falsifiers, stated FIRST:

- [F-A8] a packing exhibited but NOT WD-C1-verified through the banked parse -> REFUSED; the exhibition without
  the from-scratch verification banks nothing.
- [F-A9] the search claims exhaustion at a grade the moves cannot support -> REFUSED; the exhaustion claim's grade
  NAMED PER MOVE-SET: M1/M2/M3 exhaustive only over their own named neighborhoods; M4 greedy exhaustion NOT
  exhaustive exhaustion; M5 sampled; M6 the only exhaustive grade, and TIGHT-PROVEN banks only by M6 COMPLETING
  with no target-clique.

The branch table (frozen): (a) a packing above 36 is exhibited AND verified -> the floor SHARPENS to >= 2k-1; this
being the LAST priced re-fire in the n=14 chain, the landing row names the chain's remaining face for the main
session; (b) the exact B&B COMPLETES with no 37-clique -> TIGHT-PROVEN, demand(14) >= 71 STANDS at margin 0, THE
n=14 PACKING LANE CLOSES, the positive control re-run per the n=12 precedent; (c) the B&B cost explodes -> PRICED,
parked, the node count named (UNPROBED, never silently short). Reading rules frozen: EXCEEDS only with a
from-scratch WD-C1 PASS; STANDS with the exhaustion face named per move-set; TIGHT-PROVEN only by a COMPLETED
search; UNPROBED on budget exhaustion.

## 3. THE WORK (n=14; every candidate verified BEFORE it counted)

| move-set | what it covered | outcome |
|---|---|---|
| M1 (V0, single-vertex) | the certified 36-clique's common neighborhood | 915 candidates; the FIRST candidate (vertex 6400) extends the clique to 37 points |
| M2-M5 | not fired (a packing found at M1) | priced beside, not needed |
| M6 | not fired | the above-37 face is the next loop's face, priced |

THE VERIFICATION (before it counted): the 37-packing verified WD-C1 from scratch through the banked parse
(parse_prefix + satisfiable exec'd verbatim): 37 points, 666 pair witnesses (= C(37,2)), 703 calls + 9324 bit-test
words (= 666 x 14). PASS. refusals = [] at every grade. F-A8 NOT fired.

THE EXHAUSTION FACE PER MOVE-SET (F-A9's named grades, banked in track_a_refire2_out.json): M1 exhaustive over the
certified clique's common neighborhood (915 candidates; extended); M2/M3 not fired (a packing found at M1); M4 a
NON-EXHAUSTIVE grade (not fired; a sweep that finds nothing is a SEARCHED result, never TIGHT-PROVEN); M5 a
SAMPLED grade (not fired); M6 NOT NEEDED (a packing verified at M1). NO exhaustion claim is made anywhere in this
pass - branch (a) fired, so F-A9 has nothing to refuse and the positive control (branch (b)'s soundness face) is
correctly not fired: it prices the instrument's find side before a completed no-find banks, and no completed
no-find is banked here. The control's form (track_a_refire_control.py verbatim at the find grade) travels banked
for any future M6 no-find.

## 4. THE ADJUDICATION

- n=14: EXCEEDS-EXHIBITED. Branch (a): the floor SHARPENS to >= 73. NOT tight-proven: no exhaustion claim is made
  (M6 never fired), the packing lane at n=14 stays OPEN at the face this pass cannot read, and no positive control
  is due (no TIGHT-PROVEN reading banked).
- The falsifiers: F-A8 NOT fired (the candidate was verified from scratch before banking; refusals = []); F-A9 NOT
  fired (no exhaustion claimed anywhere; the face table names each grade).
- Branch (c) never fired: the whole re-fire-2 cost 0.5 s (the caches and the certified clique were the head
  starts).
- Reading: minDNF(SAT_14) >= 37 via the verified 37-packing under WD-L1's kernel-checked clause; hence
  demand(14) >= 2*37 - 1 = 73: THE FLOOR ROW SHARPENS from >= 71 to >= 73. The exactness face stays un-faced
  (no banked exact minDNF at n=14; not claimed here, not claimed anywhere).
- No refutation fired this pass; what moved is the floor's arithmetic on a verified certificate (the n=12
  correction row's discipline held: 2*37 - 1 = 73, checked at the registration before banking).

## 5. THE ALL-FIGURES COMPLIANCE TABLE (all 15, simultaneously)

| figure | governing line (verbatim, FIGURES_TEXT.md) | how this pass upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The readings are per object: the 37-packing, the M1 face, the arithmetic, each separate. UPHELD |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | No averaging: the row's k, witnesses, calls, costs and status are per-field (A4). UPHELD |
| Fig 1 | :23 "The ground enters as the only metric." | The grounds named per claim: the banked parse (WD-C1), the exact adjacency (the search), the census and byte gates (the reproduction). Nothing self-scores (A5). UPHELD |
| Fig 1 | :25-26 "coverage, and compression achieved ... They are frame-internal. A frame cannot score itself with a quantity it also produces." | The falsifiers and branch table were frozen BEFORE any compute (C2); the parse and the gates decided, not this pass's confidence. UPHELD |
| Fig 1 | :28 "The gap is measured per object, not per step." | One object (the above-36 face at n=14); the move-set faces named separately. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The certified 36-clique, the census gate and the cache were settled before the search and did not move; the new certificate was settled by the from-scratch parse, not by the searcher's say-so. UPHELD |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | The find side (M1 on the exact adjacency) and the decide side (the WD-C1 verifier through the banked parse) are different instruments; the verification is independent of the search that produced the candidate. UPHELD |
| Fig 2 | :33 "The anchor must not update." | Run 1220, the Run 1221 continuation and the re-fire's landed rows stand unchanged; this pass instantiates the priced re-fire, it amends nothing. UPHELD |
| Fig 2 | :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you." | The candidate was checked against the from-scratch verifier, not argued into counting. UPHELD |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The pools counted honestly: the seed (the banked 36-certificate) and the adjacency are one pool (named); the parse verification is a different pool. UPHELD |
| Fig 2 | :41 "efficient for a convention: agreement about a shared meaning is the product, not a corruption of it" | The record's declared vocabulary (the run177 encoding, the meet subcube, the demand registration, the k-packing certificate form) reused as declared. UPHELD |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The costliest face (the floor sharpening) got the strict line: the exhibition banks ONLY with the from-scratch WD-C1 pass through the banked parse. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | The pass works at the break (the unprobed above-36 face), not on landed links. UPHELD |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The escalation order held: M1 before M2-M6; no move fired before its predecessor's exhaustion or find. UPHELD |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | The break was named (the re-fire's priced residual, "ONE re-fire remains priced"); this pass reads AT it. UPHELD |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The above-36 face now has an instrument that has looked at it (M1's common neighborhood, 915 candidates, first find verified). UPHELD |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | The reading is MEASURED (the verified 37-packing; the reproduction gates GREEN), not assumed. UPHELD |
| Fig 4 | :20-21 "Only the actors, the currency and the anchor change." | The method (the refire instrument's escalation, reading rules, verification) crossed unchanged; only the target (37) and the certified seed (the 36-clique) changed. UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What came down: the p5 cache, the certified 36-clique, the reading rules - head starts, not results. What crossed up: the declared M1 iteration face. UPHELD |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | The method (verify-before-count, named exhaustion grades) is reapplicable at the next face; the 37-packing is its row's recording. UPHELD |
| Fig 4 | :24 "downward: something that makes the next search cheaper." | The head starts banked: the verified 37-clique (seed for any future face), the 915-candidate reading, the closed chain status. UPHELD |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | The round trip: the re-fire's named residual brought down onto the banked tables; the gap (the exactness face unbanked at 14; the above-37 face open) reported honestly. UPHELD |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The floor's sharpening does NOT close the demand row: minDNF's exactness at 14 is the coarser description's gap, named. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." | SUPPORT (the re-fire's own named residual), REACHABILITY (every move composes from the reused instrument and the banked cache), NOVELTY (the searched absence of any prior probe above 36). All three pass as a product. UPHELD |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | Not this pass's state; each guard named nonzero. UPHELD |
| Fig 5 | :42 "The acceptance test is a bargain, not a threshold." | 0.5 s of compute removes the last priced re-fire's residual and sharpens the floor by 2. UPHELD |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | Claims neither everything (the exactness face stays open; the above-37 face is named) nor one occasion (the verify-before-count discipline is width-generic; the method is the same instrument that closed n=12). UPHELD |
| Fig 5 | :48 "Its own output is never a measure of success." | The search's own find is not the verdict; the from-scratch WD-C1 verification is. UPHELD |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over. Nothing leaves the library. What falls is the reach." | No refutation fired this pass (no falsifier fired). UPHELD |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM." | Done: the re-fire bound as an ordinary term with its falsifiers and branch table frozen before any compute (C2), refusable by the parse like anything else. UPHELD |
| Fig 5 | :69-72 "settling is necessary for a term to be composed over, and it is not sufficient." | The row is settled by the parse; whether it composes over into the main session's built instrument stays that session's build decision. UPHELD |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | Every component composes from the reused instrument, the banked cache and the certified clique; no atom imported (no world leg opened; the question is record-internal). UPHELD |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | Per-width scope at n=14 only; no all-N claim; the all-N face stays gated on T7. UPHELD |
| Fig 6 | :28 "Which makes reachability two questions, not one. The instruments are opposed." | INWARD: the record's own bank held the certified clique, the cache and the instrument (the searched result). OUTWARD: not needed; the question closed SEARCHED-plus-INWARD. UPHELD |
| Fig 6 | :29 "inward: is our representation adequate to hold it?" | Yes: the packing question held inside the certificate form and the adjacency at the 37 grade. UPHELD |
| Fig 6 | :30 "outward: does another frame already hold it? ... Cast it in effect terms." | Not needed this loop; the deliverable is stated in effect terms regardless (the sharpened floor, the named faces). UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The re-fire improves from the refire instrument already returning (it found the 36-packing last fire). UPHELD |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | The rows bank immutably; the n=14 floor's reach can still fall on a later falsifier (a failing verification). UPHELD |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | The rooms (the certified clique, the exact adjacency, the parse) differ; the parse voted. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | The handoff from the re-fire changes the question's kind (the 36-grade's own untested face, not the 35-clique re-probed) and matches the surfaced residual. UPHELD |
| Fig 7 | :37-39 "Progress per handoff has two factors." | Fidelity: the named residual carried verbatim into the pre-registration; pressure: the census gate, the byte gate and the parse decided every face. UPHELD |
| Fig 7 | :41 "And the pool it is drawn from must be unauthored." | The pool: the banked certificates, the p5 cache, the census gates, the reused instrument; none authored by this pass. UPHELD |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." | The search ran inside the record's closure (the banked tables and instrument). UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | No absence reading is drawn from anything: this pass found and verified; the M2-M5 non-fires never happened (not fired, not read). UPHELD |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The above-37 face is unreachable-at-this-loop (M1's own find was one vertex; whether it prices as a re-fire is the main session's office), named as such. UPHELD |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone. ... that surplus is where imports live." | The surplus banked: the exhaustive neighborhood reading composed with the from-scratch verifier - the search alone banks nothing, the verifier alone banks nothing. UPHELD |
| Fig 8 | :49-50 "Two frames that overlap almost completely are one frame wearing two names." | Checked: this pass's M1 face is NOT the refire's M1 renamed; the refire probed the 35-clique's neighborhood, this pass probed the 36-clique's own untested face. UPHELD |
| Fig 8 | :53 "Residual first, frame second." | Sections 0-2 describe the residual and freeze the branches before any compute. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | One well-formed loop, one width, one question. UPHELD |
| Fig 9 | :27-28 "describe it before you go looking" | The pre-registration IS that description, frozen in the log before the first script. UPHELD |
| Fig 9 | :30 "your words are borrowed too, so describe the effect rather than the cause" | The deliverable is in effect terms: the verified 37-packing, the sharpened floor, the named faces, the next move. UPHELD |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Verdict: sharpened; lookup: the record's own banks and instrument; narrowing: the main session's order. UPHELD |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | No nothing claim is made; the above-37 face stays open and named. UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The witnesses: the verified certificate (37 points, 666 witnesses); the filters: the frozen reading rules; no filter handed the row its verdict. UPHELD |
| Fig 10 | :24 "the ground does not decay, the channel does" | The banked rows and cache are the ground; this pass is the channel, stamped with its log. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | WD-C1 cannot reconstruct the packing: it checks the k points and the C(k,2) pair conditions the certificate exhibits; producing the packing is the find side it never runs. UPHELD |
| Fig 10 | :43 "Soundness requires the checker to be unable to produce what it is checking." | The same face: the check cost (703 calls) is nowhere near the search's adjacency costs; the asymmetry is the design's own soundness line. UPHELD |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world." | No new convention authored; the move-set names are labels over the reused instrument's own structure. UPHELD |
| Fig 10 | :47 "a convention that decides an outcome has stopped being one" | No convention decides the outcome: the parse decided the verification, the adjacency decided the search. UPHELD |
| Fig 10 | :59 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | Declared: the programme profits from a sharpened floor; the frozen falsifiers and branch table bound the direction (C2); the parse is the ground. UPHELD |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on." | The rows bank either way (all branches were live when frozen); the stake survives. UPHELD |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | Every reading's provenance cited (the certified clique, the cache, the move-set); the provenance is not the verdict - the verification is. UPHELD |
| Fig 11 | :36 "Where nothing maintains anything, intelligence is a label applied afterwards ..." | NO LINE GOVERNS THIS QUANTITY: SILENT, RECORDED. |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone." | The pass's properties belong to the instruments and their grounds (the banked parse, the cache, the reused instrument), not to this pass. UPHELD |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated in section 7 (the files, the banks, the instrument). UPHELD |
| Fig 11 | :48 "You do not invent the list. You read it off the world." | The move-set list is read off the record's own instrument and the discipline's stated escalation; the residuals named. UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | No synthetic solve: the 37-packing is verified against the banked parse of the corridor's own truth table, not a harness built to pass it. UPHELD |
| Fig 11 | :73 "the habitat is where actors come from and it updates; the ground is what settles, and it does not." | The record updates (this pass lands today); the banked rows settled and do not move here. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information." | The row carries the quadruple (statement, instrument, cost, falsifier); a bare "sharpened" would record half of itself. UPHELD |
| Fig 12 | :44 "the arrangement is priced or it is free" | The arrangement (per move-set: grade, coverage, cost) is priced in the face table; nothing rides free. UPHELD |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... not recoverable from the operands." | The typed relations declared: which certified clique feeds M1, which grade can bank which status. UPHELD |
| Fig 12 | :94 "The arrangement is the substance." | The substance is the verified certificate with its derivation chain and audit, not the bare status. UPHELD |
| Fig 12 | :103-104 "Composition is recursive, and the level decides what is irreducible." | At this level the certified cliques, the cache and the instrument are settled atoms; the re-fire composes over them. UPHELD |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | The route named: the floor sharpened to 73, the faces named, the next move stated. UPHELD |
| Fig 12 | :112 "A plan is a sequence. A goal is a comparison. Progress is a subtraction. A refutation is a negation, and that one is not a bond." | The goal is a comparison (k against the target; 2k-1 against the demand); the refusable candidate discipline is the negation face. UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Held apart: the row's BITS (the certificate in track_a_refire2_out.json), the search's ACTIONS (0.5 s), the Lean lane's ACTIONS (0 invocations). Never summed (A4). UPHELD |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | The readings stay in separate fields of track_a_refire2_out.json. UPHELD |
| Fig 12 | :139-140 "Without a unary operator a system can write what a situation contains, what follows what, and how far along it is -- and it cannot write that any of those is false. A vocabulary that cannot refuse can only accumulate." | The negation written: the pass asserts NO attainment beyond what the verification paid for (no exact minDNF claim anywhere; no exhaustion claim anywhere). UPHELD |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence." | The pools kept distinct: the find grade (the certified clique's neighborhood), the parse pool (the verification); each named, none doubled. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | The re-fire is an arrangement over the closed set of landed instruments and banked objects; no seventh member claimed. UPHELD |
| Fig 13 | :116-118 "Six members, and no amount of arranging produces a seventh ... So a frame can search without end and still not arrive: infinite effort inside a finite reach." | No amount of re-reading the banks produces the verified 37-packing; the compute is the contact that arrived. UPHELD |
| Fig 13 | :128-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | The derivation chain (the refire's 36-certificate -> the seed; the p5 cache -> the adjacency; the refire instrument -> the moves; the parse -> WD-C1) is carried in the row; it is the row. UPHELD |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence." | The pass reports exactly what it lacks: the exact minDNF at 14 (unbanked), the above-37 face (open, unpriced here) - named, not filled. UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | No new operator claim; the proof's bonds are conjunction over the certificate clauses and comparison (k against the target; 2k-1 against the demand). UPHELD |
| Operators | :64-65 "|phi| = (k+1) · log₂(|atoms|+1) + (k−1) · log₂(|bonds|)" | No bit-face claim made; the declared currency stays TERMS (the certificate's point/pair counts). UPHELD |
| Operators | :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | The operating line: the pass's refusable discipline (a candidate counts only verified; refusals = [] here) is the negation that carries the row. UPHELD |
| Symbols | :37-39 R "the residual ... it is always a slice: what cannot be perceived yet is residual and simply cannot be read." | The exact minDNF at 14 and the above-37 face are the slice this pass cannot read; named as residual, not solved. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | The grounds named per claim: the banked parse (WD-C1), the exact adjacency (the search), the banked rows (the targets). UPHELD |

No figure line governs which candidate of M1's 915 the extension lands on beyond the verification's own pricing:
the first candidate verified; the iteration face is a declared extension of the reused instrument's M1, named in
the pre-registration.

## 6. THE ROWS

**ROW REFIRE2-1 (n=14, EXCEEDS):** THE FLOOR SHARPENS TO >= 73. A 37-packing is exhibited at M1 (single-vertex
extension of the certified 36-clique, which has 915 single-vertex extension candidates, first tested this pass;
the first candidate, vertex 6400, extends) and WD-C1-verified from scratch through the banked parse BEFORE it
counted (37 points, 666 pair witnesses, 703 calls + 9324 bit-test words): minDNF(SAT_14) >= 37, hence
demand(14) >= 2*37 - 1 = 73: the floor row SHARPENS from >= 71 to >= 73. M2-M6 not fired (a packing found at M1).
The reproduction gates GREEN (census 8124; byte-equal to wf_v3_attempt.ftab_for). Cost: 0.5 s.

Scope line: THIS ROW IS A MEASUREMENT ROW ON THE BANKED TRUTH TABLE AT n = 14 ONLY: the sharpened floor is a
measurement reading under WD-L1's kernel-checked clause, never an all-N statement, never a circuit-hardness lower
bound, NOT a P=NP or P!=NP claim, NOT an impossibility claim. The exactness face at 14 stays un-faced (no banked
exact minDNF). The packing ABOVE 37 is named residual: whether it prices as a further re-fire is THE MAIN
SESSION'S OFFICE (this was the last re-fire priced in this chain; nothing further is priced or fired here).
Falsifiers: F-A8 (not fired), F-A9 (not fired). T7 stays PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW REFIRE2-2 (THE NO-EXHAUSTION ROW):** NO exhaustion claim is made anywhere in this pass. Branch (a) fired at
M1; M6 never ran; the positive control is therefore correctly not fired (per the frozen branch table, the control
is branch (b)'s soundness face: it prices the instrument's find side before a completed no-find banks, and no
completed no-find is banked here). The control's form travels banked (track_a_refire_control.py verbatim at the
find grade) for any future M6 no-find. The face table (section 3) names each move-set's grade.

Scope line: THIS ROW IS A NAMING ROW ON THE MOVE-SETS' GRADES ONLY: it prices what M1 covered and what M2-M6
could have, so no later reading can mistake this pass's EXCEEDS for a closed lane. NOT a P=NP or P!=NP claim.
Circle.

**ROW REFIRE2-3 (THE NEXT MOVE):** the priced queue, in the main session's order: (1) at n=14 the packing lane
stays OPEN: the above-37 face is named residual (the 915-candidate loose neighborhood suggests the grade is
reachable; the landing row claims nothing about it); whether it prices as a further re-fire is the main session's
office; (2) at n=12 the packing lane's sharpening face is CLOSED (ROW REFIRE-1 stands); the only routes left on
the n=12 demand row are the exactness face and the consumption row at 12 (both un-faced until a banked exact
minDNF exists; the ladder's office); (3) the consumption row at n = 12 / 14 stays UN-FACED until a banked exact
minDNF exists at those widths (named, priced, not silently short); (4) n=6's sterms face (a 2-term DNF; trivial,
priced); (5) the T7 contact gate [priced, NEVER ATTEMPTED]; (6) the falsifier-bearing measurements [the 24 census;
the w22 exact census]. THE ORDER IS THE MAIN SESSION'S OFFICE, not this pass's.

## 7. THE UNKNOWNS NAMED AND THE CLOSURE SEARCHED

The unknowns: (1) the packing ABOVE 37 at n=14 (named residual, unpriced in this chain - the re-fire pricing is
the main session's office); (2) the exact minDNF at n=12 and n=14 (unbanked in the record; the exactness face is
the ladder's office); (3) the consumption row at n=6 (the sterms face, trivial) and at n=12/14 (UN-FACED);
(4) T7's landing (the one promotion; the all-N face); (5) the 24 census and the w22 exact census (the
falsifier-bearing measurements, unfired); (6) the demand side's find/check ratio (P7) and the fractional-rung face
(P6), both priced beside, untouched; (7) the certificate's compression face (priced open); (8) the terms-to-bits
exchange rate (carried unchanged, a gap for Isaiah).

The closure searched: the canonical corpus in full (instructions.txt, WATSON_Custom_GPT.md, THE_FORMULA.md,
FIGURES_TEXT.md all 15 figures + Operators + Symbols, TRAPPINGS.md, LOCAL_PRACTICE.md, CANDIDATES.md); the
governing rows (watson_track_a.md / Run 1220 + both appends in full); the banked outputs (track_a_refire_out.json:
the 36-certificate, the 1222-candidate reading, no packing above 36 banked anywhere); the reused instrument
(track_a_refire.py in full, its verifier and B&B reused verbatim; track_a_refire_control.py's control form); the
p5 cache (n14, P-matched); the lane state (0 lean/lake processes). No world leg opened: the question is
record-internal; re-fetching would duplicate the same evidence pool (Fig 8 :49-50).

Disciplines held: the pre-registration frozen before any compute (C2); SEARCHED asked first (A3); never average
(A4); nothing self-scores (A5) - the banked parse, the exact adjacency and the reproduction gates are the grounds;
the mode stated (A7); one well-formed question per loop (the last priced re-fire in the n=14 chain); direction
checked (C2: the falsifiers and branch table frozen first); every row carries the scope line; the Lean lane
untouched [0 invocations; the lane stays FREE]; no existing watson_* file edited other than this append; no .lean
file touched; TETHER_VPVNP_TRANSFER_RECORD.md NOT written; unique logs track_a_refire2_*.log in Temp\opencode; no
em-dashes in this document's own prose (verbatim quotes preserved as found). NO P=NP OR P!=NP CLAIM ANYWHERE. No
all-N statement. T7 never attempted. P VS NP: OPEN. Circle.

---

# TRACK-A CHAIN-TO-TERMINAL - THE n=14 PACKING LANE RUNS TO ITS TERMINAL FACE: PRICED-PARKED AT k*=78 (NODES 17,609 NAMED), DEMAND(14) >= 155 VIA 41 VERIFIED SHARPENINGS (the follow-up pass to the re-fire-2 above)

Date: 2026-12-11. One subagent pass, one well-formed question iterated as a chain (the chain-to-terminal pass:
each found packing becomes the next seed; M1 extension first, then drop-1, then M6 on exhaustion, until the exact
B&B completes with no (k+1)-packing or its node count explodes). Files: scripts/track_a_chain.py (new), the
pre-registration track_a_chain_prereg_20261211.log (Temp opencode, frozen BEFORE any compute; ONE declared
mid-flight ADDENDUM appended to the same log, clearly marked, the frozen text untouched), this APPEND (Run 1220
and all prior appends' content above untouched), track_a_chain_out.json (Temp opencode, banked). Logs:
track_a_chain_20261211_164049.log (the FIRST firing, KILLED at 168.6 s on the defect ROW CHAIN-3 names; its
37 -> 74 climb is a banked reading subsumed by the corrected firing's own ledger) and
track_a_chain_20261211_164455.log (the corrected firing, run to the terminal face). NO Lean invocation of any
kind (the lane stays FREE; the consumption row at n=14 stays UN-FACED until a banked exact minDNF exists; noted,
not forced). The instrument REUSED, never reimplemented: track_a_refire2.py's structure verbatim (the banked
encoding exec'd, the census gate, the ftab byte-equality gate, the p5 adjacency cache n14, the WD-C1 verifier
verbatim, the exact B&B verbatim), with the declared extensions: the ladder ITERATES and M2 is exhaustive at its
grade with verify-before-count; M3 is RE-READ at its structural face (ROW CHAIN-3). TETHER_VPVNP_TRANSFER_RECORD.md
NOT written (the main session stamps). No existing watson_* file edited other than this append. No .lean file
touched. Unique logs track_a_chain_*.log in Temp\opencode.

Mode: **grounded** (A7). The banked rows settle the targets; the banked parse is the ground for WD-C1; the exact
adjacency is the ground for the search; M6's completion or budget state is the ground for the terminal face.
Nothing in this pass scores itself.

## 0. THE QUESTION (one, well-formed)

WHAT IS THE n=14 PACKING LANE'S TERMINAL FACE: run the move ladder above 37 iteratively until EITHER the exact
B&B COMPLETES with no (k+1)-packing [TIGHT-PROVEN, the lane CLOSES, the positive control per the n=12 precedent]
OR the B&B's node count explodes [PRICED-PARKED, the node count named], every sharpening verified WD-C1 from
scratch before it counts.

Effect terms: the answer decides where demand(14)'s floor finally stands at the packing grade and whether the
lane closes. Cost of a wrong reading: a floor sharpened without a verified packing would re-price the demand
lane's reach; an exhaustion claimed at a grade the moves cannot support would close a lane that is open; a park
declared without a node count would be unmeasured. Undoable: the floors are measurement readings, re-readable;
the park is priced, not proven; the chain's ledger names every seed it consumed.

## 1. SEARCHED (A3, first)

- THE LANE: 0 lean/lake processes at this pass's start and at its end. THE LANE FREE.
- THE SEED: the banked 37-packing (track_a_refire2_out.json, Run 1222's ROW REFIRE2-1: 37 points, 666 pair
  witnesses, WD-C1 PASS banked; 915 single-vertex extension candidates). RE-VERIFIED from scratch at chain start
  before the first step (WD-C1 PASS; 703 calls + 9324 bit-test words).
- THE INSTRUMENT'S BANKED FORM (track_a_refire2.py, REUSED verbatim): M1 V0 single-vertex probes; M2 MR-1
  drop-1; M3 MR-2 drop-2; M4 greedy; M5 restarts; M6 the exact B&B decision search (node budget 2e6, deadline
  600 s), the ONLY move-set that can bank TIGHT-PROVEN. The p5 cache p5_reach_adjcache_n14.npz (8124 one-points,
  P-matched to the census gate).
- No packing above 37 is banked anywhere in the record (p5 tops at 33; floor probe 34; cont sharpen 35; refire
  36; refire2 37). SEARCHED verdict: the absence is a banked SEARCHED result, not a proof of absence (Fig 8 :39);
  the chain's first step then converted it.

## 2. THE PRE-REGISTRATION (C2) AND THE TIGHTENED BINDING IN FORCE

Frozen verbatim in track_a_chain_prereg_20261211.log BEFORE the first script ran. The falsifiers, stated FIRST:
- [F-A8] an unverified exhibition -> REFUSED; the exhibition without the from-scratch verification banks nothing.
- [F-A9] an exhaustion claim below M6-completed -> REFUSED; the grade named per move-set (M1/M2/M3 exhaustive
  only over their own named neighborhoods; M4 greedy and M5 sampled cannot bank any exhaustion; M6 is the only
  exhaustive grade).
- [F-A10] a park declared without the node count named -> REFUSED.

The branch table (frozen): (a) the chain reaches M6-completion with no (k+1)-packing -> TIGHT-PROVEN at k*,
demand(14) >= 2k*-1 at margin 0, the lane closes, the positive control runs; (b) the B&B explodes at some k ->
PRICED-PARKED at k*, the node count named, the floor >= 2k*-1 stands verified; (c) a hard wall -> the state
named, the park priced.

THE TIGHTENED TIGHT-PROVEN CLAUSE (the user's correction, IN FORCE before the adjudication): a negative search
is only a proof if the search is exhaustive. The tight-proven branch may fire ONLY IF the M6 no-find carries ALL
FOUR of: [T1] the exactness face (the no-find states WHAT it is exhaustive over, the candidate set named
exactly); [T2] no fallback trigger fired (no heuristic fallback, no early exit, no sample-then-extrapolate in
the M6 path); [T3] the node count complete (named AND terminal, a completed count, not a stopped one); [T4] the
enumeration exhaustive over the candidate set (M6 COMPLETED). Practical binding [1], carried into the script's
branch logic: the budget is a PARK trigger, not a tight-proof trigger; M6 completing WITHIN budget with no
(k+1)-clique is tight-proven, M6 hitting the budget is priced-parked with the node count named. Practical
binding [2]: any tight-proven row banked here must quote T1-T4 explicitly. Practical binding [3]: the positive
control remains the tight branch's soundness face as banked. The script's branch logic was written to exactly
this shape before the corrected firing; the adjudication below reads only to the faces it licenses.

## 3. THE CHAIN (41 banked steps; every banked packing WD-C1-verified from scratch BEFORE it counted)

### 3a. THE SHARPENING LEDGER (the chain's landings, per step in track_a_chain_out.json)

Seed: the certified 37-packing (Run 1222, re-verified at chain start). The ladder banked 41 verified steps:

| grades | steps | found at | the moves |
|---|---|---|---|
| 37 -> 66 | 1-29 | M1 | single-vertex extensions, iterated (the first candidate verified at every grade) |
| 66 -> 67, 70 -> 74, 75 -> 76, 76 -> 78 | 30, 34-37, 40, 41 | M2 | drop-1 reconstructions (M1's common neighborhood empty at those grades) |
| 67 -> 70, 77 -> 78 | 31-33, 41 | M1 | single-vertex extensions after the M2 assists |
| 74 -> 75 | 38 | M6 | the exact B&B COMPLETED (nodes = 76, 1.4 s) WITH a 75-clique; verified; banked; the chain continued |

The final banked packing: 78 points, 3003 pair witnesses (= C(78,2)), WD-C1 from-scratch PASS at its banking
(step 41: 3081 calls + 42042 bit-test words). Reading: minDNF(SAT_14) >= 78, hence demand(14) >= 2*78 - 1 = 155:
the floor row SHARPENS from >= 73 (Run 1222) to >= 155, a sharpening by 82 through 41 verified steps. The
arithmetic checked at the demand registration before banking (the n=12 correction row's discipline held:
2*78 - 1 = 155).

### 3b. THE TWO M6 INVOCATIONS AND THE TERMINAL FACE

- M6 AT GRADE 74 (for a 75-clique): fired on M1+M2's exhaustion. M1: 0 candidates (the common neighborhood
  empty). M2: all 74 drop-1 neighborhoods swept, 0 candidate verifications (every drop-1 neighborhood held fewer
  than 2 candidates). M3: the SAME-GRADE face (ROW CHAIN-3): all 2701 drop pairs swept, all with candidate
  edges, the first reconstruction verified genuine, NO banking. M6 then COMPLETED at 76 nodes (1.4 s) WITH a
  75-clique: verified WD-C1 from scratch, banked, the chain continued at grade 75. This was a FIND completion,
  not a no-find: it banks a sharpening, never a tightness.
- M6 AT GRADE 78 (for a 79-clique): fired on M1+M2+M3's exhaustion (M1: 0 candidates; M2: all 78 drop-1
  neighborhoods, 0 candidate verifications; M3: the same-grade face, all 3003 drop pairs swept, the first
  reconstruction verified genuine). THE B&B EXHAUSTED ITS DECLARED BUDGET WITHOUT COMPLETING: nodes = 17,609,
  deadline 600 s hit, completed = False. THE TERMINAL FACE: PRICED-PARKED at k*=78. The node count is NAMED
  (F-A10 satisfied). Per the tightened binding [1], the budget is a PARK trigger, not a tight-proof trigger: NO
  tight-proven reading is banked anywhere in this pass.
- The positive control: NOT fired. No tight-proven reading was banked (the chain's one M6 completion was a
  find), so the control (the tight branch's soundness face per the frozen branch table, the refire precedent's
  form) had nothing to price. Its form travels banked (track_a_refire_control.py verbatim) for any future M6
  no-find.
- M4/M5: skipped by pre-registration at every grade (a greedy/sampled find is dominated by M6's find; a greedy
  or sampled no-find is a SEARCHED result, never TIGHT-PROVEN; F-A9). Their faces are named, not read.

### 3c. THE FIRST FIRING'S DEFECT AND ITS CORRECTION (ROW CHAIN-3's substance)

The first firing (track_a_chain_20261211_164049.log, killed at 168.6 s) exposed a structural face the frozen
prereg's M3 row did not state: MR-2 drop-2 removes 2 vertices and adds 2, so EVERY M3 candidate is exactly
grade k and can NEVER bank k+1. The first firing's defect: its loop banked the same-grade M3 finds, cycling at
grade 74 forever (its steps 40+ banked 74-packings without climbing and never reached M6). The process was
killed, the correction declared in the prereg log's ADDENDUM (appended, marked, the frozen text untouched), the
ladder corrected (M2/M3 candidates bank only when ABOVE the current grade; M3 fires only at a grade where M1
and M2 have both exhausted, sweeps all drop pairs for its coverage face, verifies its first reconstruction as
the genuineness face, and banks nothing), and the chain re-run from the banked seed. The first firing's climb
(37 -> 74, every step verified) is subsumed by the corrected firing's own deterministic ledger. F-A9's own logic
is what caught the defect: a same-grade find banked as a sharpening would have been an exhaustion-shaped
mis-reading; the corrected loop prices it as the refire1 n=12 precedent already had ("SAME GRADE, not above 30;
exhausted for the target").

## 4. THE ADJUDICATION

- TERMINAL FACE: PRICED-PARKED at k*=78. Branch (b) of the frozen table. The node count is named: 17,609 nodes,
  the 600 s deadline hit, completed = False, against the declared budget (2e6 nodes / 600 s per invocation).
- demand(14)'s FINAL VALUE in the chain: >= 155 (from the verified 78-packing; every one of the 41 banked steps
  WD-C1-verified from scratch through the banked parse; refusals = [] at every grade).
- THE TIGHT-PROVEN BRANCH DID NOT FIRE, and the tightened clause's four guards are quoted here as the
  compliance face of the branch that did NOT fire: [T1] a tight-proven row would have stated the candidate set
  exactly: the B&B ranges over all 8124 one-points of SAT_14 under the exact minlist adjacency, and the
  candidate set for a tight reading at grade k+1 is every (k+1)-subset of those one-points that is a clique in
  that graph, which is exactly the k-packing certificate form's candidate set; [T2] the M6 path carries no
  heuristic fallback, no early exit, no sample-then-extrapolate (the Budget exception is the declared park
  trigger, not a truncation passed off as a no-find); [T3] a tight-proven row's node count would be named AND
  terminal (completed = True); this pass's terminal count (17,609) is terminal as a STOP, not a completion
  (completed = False): the two columns of the discipline, the exact no-find for tightness, the named node count
  for a park; [T4] the enumeration banks as exhaustive only by M6 COMPLETING, which did not happen at grade 78.
  A NO-FIND FROM A TRUNCATED SEARCH IS NOT A NO-FIND: nothing at grade 78 is claimed beyond the park.
- The falsifiers: F-A8 NOT fired (refusals = [] at every grade; every banked candidate passed the from-scratch
  verification before it counted; the one M6 find verified). F-A9 NOT fired (no exhaustion claim below
  M6-completed anywhere: the M1/M2 exhaustions are named over their own neighborhoods, the M3 faces are
  same-grade structural faces, never exhaustion claims; the only M6 completion was a find). F-A10 SATISFIED
  (the park carries its node count and its budget face).
- Branch (c) never fired: no hard wall beyond the declared budgets; the total cost 643.7 s (the park's own
  600 s deadline is 93 percent of it).
- The exactness face at n=14 stays un-faced (no banked exact minDNF; not claimed here, not claimed anywhere).
  The consumption row at n=14 stays un-faced. T7 stays PRICED and NEVER ATTEMPTED.

## 5. THE ALL-FIGURES COMPLIANCE TABLE (all 15, simultaneously)

| figure | governing line (verbatim, FIGURES_TEXT.md) | how this pass upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The readings are per step and per grade: the 41 ledger rows, the two M6 invocations, the park, each separate. UPHELD |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | No averaging: each step's k, witnesses, calls, costs and found-at are per-field (A4); the chain never summarizes itself into one density. UPHELD |
| Fig 1 | :23 "The ground enters as the only metric." | The grounds named per claim: the banked parse (WD-C1), the exact adjacency (the search), M6's completion or budget state (the terminal face). Nothing self-scores (A5). UPHELD |
| Fig 1 | :25-26 "coverage, and compression achieved ... They are frame-internal. A frame cannot score itself with a quantity it also produces." | The falsifiers, the branch table and the tightened T1-T4 clause were frozen BEFORE any compute; the parse, the adjacency and the budget state decided. UPHELD |
| Fig 1 | :28 "The gap is measured per object, not per step." | One object per step (the grade above); the park is one object with its own face. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The banked seed, the cache and the census gate were settled before the chain and did not move; every new certificate was settled by the from-scratch parse, not by the searcher's say-so. UPHELD |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | The find side (M1/M2/M6 on the exact adjacency) and the decide side (the WD-C1 verifier through the banked parse) are different instruments; no verification ever scored its own find. UPHELD |
| Fig 2 | :33 "The anchor must not update." | Run 1220 and all prior appends' landed rows stand unchanged; this pass instantiates the priced chain, it amends nothing (the correction row names the first firing's defect, it amends no banked kernel content). UPHELD |
| Fig 2 | :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you." | Every candidate was checked against the from-scratch verifier, not argued into counting; the same-grade finds were refused banking by structure, not negotiated into it. UPHELD |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The pools counted honestly: the seed and the adjacency are one pool (named); the parse verification is another. No tight-proven agreement was claimed anywhere. UPHELD |
| Fig 2 | :41 "efficient for a convention: agreement about a shared meaning is the product, not a corruption of it" | The record's declared vocabulary (the run177 encoding, the meet subcube, the demand registration, the k-packing certificate form) reused as declared. UPHELD |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The costliest face (the park, a lane's terminal state) got the strictest line: the node count named, the budget named, the T1-T4 face quoted, no tightness claimed. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | The pass works at the break (the unprobed above-37 face), not on landed links. UPHELD |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The ladder order held: M1 before M2 before M3's face before M6 at every terminal grade; each banked seed consumed the last one's verified certificate. UPHELD |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | The break was named (Run 1222's residual, the above-37 face); this pass reads AT it, step by step. UPHELD |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The above-37 face now has an instrument that has looked at it through 41 grades and two M6 invocations. UPHELD |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | Every landing is MEASURED (the verified packings; the two M6 node counts), not assumed. UPHELD |
| Fig 4 | :20-21 "Only the actors, the currency and the anchor change." | The method (the refire instrument's verifier, B&B, gates) crossed unchanged; only the seeds and the grades moved. UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What came down: the p5 cache, the banked 37-certificate, the reading rules; what crossed up: the iterating-ladder discipline and the M3 structural face. UPHELD |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | The method (verify-before-count, the above-grade banking rule, the park-with-node-count form) is reapplicable at the next width or grade; the 78-packing is its row's recording. UPHELD |
| Fig 4 | :24 "downward: something that makes the next search cheaper." | The head starts banked: the verified 78-clique (seed for any future face), the named node count, the priced park. UPHELD |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | The round trip: the chain named in the follow-up's mandate brought down onto the banked tables; the gap (the park, not a closure) reported honestly. UPHELD |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The park is the measurement of what this instrument's budget cannot hold at grade 78; it is named, not papered over. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." | SUPPORT (Run 1222's own named residual and the 915-candidate looseness), REACHABILITY (every move composes from the reused instrument and the banked cache), NOVELTY (the searched absence of any prior probe above 37). All three pass as a product. UPHELD |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | Not this pass's state; each guard named nonzero. UPHELD |
| Fig 5 | :42 "The acceptance test is a bargain, not a threshold." | 643.7 s of compute removes a 37-grade residual, banks 41 verified sharpenings, and prices the lane's terminal state with its node count. UPHELD |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | Claims neither everything (no tightness, no exact minDNF, the park named) nor one occasion (the ladder discipline is width-generic; 41 grades landed). UPHELD |
| Fig 5 | :48 "Its own output is never a measure of success." | The search's own finds are not the verdict; the from-scratch WD-C1 verification is. UPHELD |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over. Nothing leaves the library. What falls is the reach." | A refutation is banked: the first firing's same-grade banking defect (ROW CHAIN-3). Nothing left the library; what fell is that loop's standing to bank same-grade finds. UPHELD |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM." | Done: the chain bound as an ordinary term with its falsifiers, branch table and the tightened T1-T4 clause frozen before any compute (C2), refusable by the parse and the budget state like anything else. UPHELD |
| Fig 5 | :69-72 "settling is necessary for a term to be composed over, and it is not sufficient." | The rows are settled by the parse and the budget state; whether they compose over into the main session's built instrument stays that session's build decision. UPHELD |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | Every component composes from the reused instrument, the banked cache and the certified seed; no atom imported (no world leg opened; the question is record-internal). UPHELD |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | Per-width scope at n=14 only, at the k-packing certificate form and instrument; no all-N claim; the all-N face stays gated on T7. UPHELD |
| Fig 6 | :28 "Which makes reachability two questions, not one. The instruments are opposed." | INWARD: the record's own bank held the seed, the cache and the instrument (the searched result). OUTWARD: not needed; the question closed SEARCHED-plus-INWARD. UPHELD |
| Fig 6 | :29 "inward: is our representation adequate to hold it?" | Yes: the packing question held inside the certificate form and the adjacency through 41 grades. UPHELD |
| Fig 6 | :30 "outward: does another frame already hold it? ... Cast it in effect terms." | Not needed this loop; the deliverable is stated in effect terms regardless (the park, the node count, the floor). UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The chain improves from the refire instrument already returning (it found the 36 and 37-packings); the corrected loop improves from the first firing's own defect. UPHELD |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | The rows bank immutably; the floor's reach can still fall on a later falsifier; the park can be re-opened only by a wider budget or a wider move-set (named). UPHELD |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | The rooms (the certified seed, the exact adjacency, the parse) differ; the parse and the budget state voted. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Each step's room is the next grade's own face (the 36-clique's neighborhood was re-probed at 37; each new seed's own face after), not the last room renamed. UPHELD |
| Fig 7 | :37-39 "Progress per handoff has two factors." | Fidelity: the named residual carried verbatim into the prereg; pressure: the parse, the adjacency and the budget state decided every face. UPHELD |
| Fig 7 | :41 "And the pool it is drawn from must be unauthored." | The pool: the banked certificates, the p5 cache, the census gates, the reused instrument; none authored by this pass. UPHELD |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." | The chain ran inside the record's closure (the banked tables and instrument); the sharpenings are visit-order results over the same atoms. UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | Honored: NO absence reading is banked anywhere; the M2 no-finds are named over their own neighborhoods; the M6 budget state is a park, never a no-find proof. UPHELD |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The above-78 face is UNREACHABLE-AT-THIS-BUDGET (17,609 nodes, the deadline hit), named as exactly that fact, with its instruction (a wider budget or a wider move-set); never claimed absent. UPHELD |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone. ... that surplus is where imports live." | The surplus banked: the iterating ladder composed with the from-scratch verifier; the search alone banks nothing, the verifier alone banks nothing. UPHELD |
| Fig 8 | :49-50 "Two frames that overlap almost completely are one frame wearing two names." | Checked: this pass's M6-at-78 park is NOT the n=12 M6 completion renamed; one completed, one hit its budget; the faces are separate rows. UPHELD |
| Fig 8 | :53 "Residual first, frame second." | Sections 0-2 describe the residual and freeze the branches before any compute. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | One well-formed question (the terminal face), split per grade at the readings; the park and the sharpenings are separate facts. UPHELD |
| Fig 9 | :27-28 "describe it before you go looking" | The pre-registration IS that description, frozen in the log before the first script. UPHELD |
| Fig 9 | :30 "your words are borrowed too, so describe the effect rather than the cause" | The deliverable is in effect terms: the floor 155, the park with its node count, the named faces. UPHELD |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Verdict: parked at 78; lookup: the record's own banks and instrument; narrowing: the main session's order. UPHELD |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The grade-78 room was NOT sealed to the end (the search stopped at its budget): the pass claims a park, not a closure, exactly as this line demands. UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The witnesses: the 41 verified certificates, the two M6 node counts; the filters: the frozen reading rules and the budget; no filter handed a row its verdict (the budget handed a PARK, which is what filters are allowed to produce). UPHELD |
| Fig 10 | :24 "the ground does not decay, the channel does" | The banked rows and cache are the ground; this pass is the channel, stamped with its logs. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | WD-C1 cannot reconstruct the packing: it checks the k points and the C(k,2) pair conditions the certificate exhibits; producing the packing is the find side it never runs. UPHELD |
| Fig 10 | :43 "Soundness requires the checker to be unable to produce what it is checking." | The same face: the check costs (741 to 3081 calls per step) are nowhere near the search's adjacency costs; the park got the additional named-node-count face because its searcher and its verifier share the instrument class. UPHELD |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world." | No new convention authored; the move-set names and the T1-T4 labels are discipline labels over the reused instrument's own structure. UPHELD |
| Fig 10 | :47 "a convention that decides an outcome has stopped being one" | No convention decides the outcome: the parse decided the verifications, the adjacency decided the search, the budget state decided the park. UPHELD |
| Fig 10 | :59 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | Declared: the programme profits from a sharpened floor and a priced park; the frozen falsifiers, branch table and T1-T4 clause bound the direction (C2). UPHELD |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on." | The rows bank either way (all branches were live when frozen); the stake survives. UPHELD |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | Every step's provenance cited (the seed, the cache, the move-set, the M6 node count); the provenance is not the verdict, the parse and the budget state are. UPHELD |
| Fig 11 | :36 "Where nothing maintains anything, intelligence is a label applied afterwards ..." | NO LINE GOVERNS THIS QUANTITY: SILENT, RECORDED. |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone." | The pass's properties belong to the instruments and their grounds (the banked parse, the cache, the reused instrument), not to this pass. UPHELD |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated in section 7 (the files, the banks, the instrument, the logs). UPHELD |
| Fig 11 | :48 "You do not invent the list. You read it off the world." | The move-set list is read off the record's own instrument and the chain's declared ladder; the residuals named. UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | No synthetic solve: every banked packing is verified against the banked parse of the corridor's own truth table, not a harness built to pass it. UPHELD |
| Fig 11 | :73 "the habitat is where actors come from and it updates; the ground is what settles, and it does not." | The record updates (this pass lands today); the banked rows settled and do not move here. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information." | Each row carries the quadruple (statement, instrument, cost, falsifier); a bare "parked" or "sharpened" would record half of itself. UPHELD |
| Fig 12 | :44 "the arrangement is priced or it is free" | The arrangement (per step: grade, move-set, cost; the park: node count and budget) is priced in the tables; nothing rides free. UPHELD |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... not recoverable from the operands." | The typed relations declared: which seed feeds which step, which grade can bank which status, which state can bank the park. UPHELD |
| Fig 12 | :94 "The arrangement is the substance." | The substance is the 41-step ledger with its verification costs and the named park, not the bare floor number. UPHELD |
| Fig 12 | :103-104 "Composition is recursive, and the level decides what is irreducible." | At this level the certified seed, the cache and the instrument are settled atoms; the chain composes over them. UPHELD |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | The route named: 41 grades, two M6 invocations, one find, one park, the next moves. UPHELD |
| Fig 12 | :112 "A plan is a sequence. A goal is a comparison. Progress is a subtraction. A refutation is a negation, and that one is not a bond." | The goal is a comparison (k against the target; 2k-1 against the demand); the drop moves are the subtractions; the correction row is the negation that carried the loop's defect. UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Held apart: the rows' BITS (the certificates in track_a_chain_out.json), the chain's ACTIONS (643.7 s, of which the park's 600 s deadline), the Lean lane's ACTIONS (0 invocations). Never summed (A4). UPHELD |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | The readings stay in separate fields of track_a_chain_out.json. UPHELD |
| Fig 12 | :139-140 "Without a unary operator a system can write what a situation contains, what follows what, and how far along it is -- and it cannot write that any of those is false. A vocabulary that cannot refuse can only accumulate." | The negation written: the park refuses any tightness claim at grade 78 (the T1-T4 face quoted); the correction row refuses same-grade banking; the pass asserts NO attainment beyond what the verifications paid for. UPHELD |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence." | The pools kept distinct: the find grades (M1/M2/M6 on the adjacency), the parse pool (the verification), the budget state (the park); each named, none doubled. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | The chain is an arrangement over the closed set of landed instruments and banked objects; no seventh member claimed. UPHELD |
| Fig 13 | :116-118 "Six members, and no amount of arranging produces a seventh ... So a frame can search without end and still not arrive: infinite effort inside a finite reach." | The park is the finite reach made explicit at grade 78: 17,609 nodes inside the budget's window did not complete the enumeration; the pass reports the reach it hit, not an arrival. UPHELD |
| Fig 13 | :128-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | The derivation chain (Run 1222's certificate -> the seed; the p5 cache -> the adjacency; the refire instrument -> the moves; the parse -> WD-C1; the budget -> the park) is carried in the rows; it is the row. UPHELD |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence." | The pass reports exactly what it lacks: the completion of the grade-78 enumeration (unreached at this budget), the exact minDNF at 14 (unbanked), the consumption row at 14 (un-faced) - named, not filled. UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | No new operator claim; the proof's bonds are conjunction over the certificate clauses and comparison (k against the target; 2k-1 against the demand; nodes against the budget). UPHELD |
| Operators | :64-65 "|phi| = (k+1) · log₂(|atoms|+1) + (k−1) · log₂(|bonds|)" | No bit-face claim made; the declared currency stays TERMS (the certificates' point/pair counts). UPHELD |
| Operators | :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | The operating line: the drop moves are subtractions (the M2/M3 grades), and the park's T1-T4 face is the refusal of the tightness claim the budget cannot support. UPHELD |
| Symbols | :37-39 R "the residual ... it is always a slice: what cannot be perceived yet is residual and simply cannot be read." | The un-completed grade-78 enumeration, the exact minDNF at 14 and the consumption row at 14 are the slice this pass cannot read; named as residual, not solved. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | The grounds named per claim: the banked parse (WD-C1), the exact adjacency (the search), the budget state (the park), the banked rows (the targets). UPHELD |

No figure line governs how far an iterating ladder may climb before its first M6 invocation beyond the
discipline's own pricing: the ladder fired M6 only where M1 and M2 had both exhausted at a grade, named per
grade in section 3b.

## 6. THE ROWS

**ROW CHAIN-1 (THE SHARPENING LEDGER, LANDED):** THE n=14 FLOOR SHARPENS FROM >= 73 TO >= 155 THROUGH 41
VERIFIED STEPS. From the certified 37-packing (Run 1222, re-verified at chain start, 703 calls + 9324 bit-test
words), the iterating ladder banked 41 verified steps to a 78-packing (78 points, 3003 pair witnesses, WD-C1
from-scratch PASS at its banking: 3081 calls + 42042 bit-test words; refusals = [] at every grade): minDNF(SAT_14)
>= 78, hence demand(14) >= 2*78 - 1 = 155. The moves: M1 single-vertex extensions at 33 grades, M2 drop-1
reconstructions at 7 grades, M6 one verified find at grade 74 (the B&B completed at 76 nodes with a 75-clique).
Cost: 643.7 s total including the park's own 600 s deadline. F-A8 not fired.

Scope line: THIS ROW IS A MEASUREMENT ROW ON THE BANKED TRUTH TABLE AT n = 14 ONLY: the sharpened floor is a
measurement reading under WD-L1's kernel-checked clause, never an all-N statement, never a circuit-hardness
lower bound, NOT a P=NP or P!=NP claim, NOT an impossibility claim. The exactness face at 14 stays un-faced (no
banked exact minDNF). T7 stays PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW CHAIN-2 (THE TERMINAL FACE, PRICED-PARKED):** THE n=14 PACKING LANE'S CHAIN TERMINATES IN A PARK AT
k*=78, THE NODE COUNT NAMED. At grade 78, on M1+M2+M3's full exhaustion (M1: 0 candidates; M2: 78 drop-1
neighborhoods, 0 candidate verifications; M3: the same-grade face), the exact B&B decision search for a
79-clique EXHAUSTED ITS DECLARED BUDGET WITHOUT COMPLETING: nodes = 17,609, the 600 s deadline hit,
completed = False, against the declared budget (2e6 nodes / 600 s). Per the tightened binding [1], the budget
is a PARK trigger, not a tight-proof trigger: NO tight-proven reading is banked; the floor >= 155 stands
verified. The positive control is NOT fired (no tight-proven reading was banked; the chain's one M6 completion
was a find). The control's form travels banked for any future M6 no-find. The park's honest residue: the
above-78 face is UNREACHABLE-AT-THIS-BUDGET (Fig 8 :40-43), a different fact from absent; a wider budget or a
wider move-set re-opens it.

Scope line: THIS ROW IS A PARK ROW ON THE BANKED TRUTH TABLE AT n = 14 ONLY, AT THE k-PACKING CERTIFICATE FORM
AND INSTRUMENT: it names the node count (17,609), the budget face (2e6 nodes / 600 s per invocation), and the
grade (78) at which the enumeration stopped; it banks NO tight-proven reading, NO exhaustion, NO absence, NO
claim about what exists above 78. Not an all-N statement, never a circuit-hardness lower bound, NOT a P=NP or
P!=NP claim. F-A10 satisfied. T7 stays PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW CHAIN-3 (THE CORRECTION ROW):** THE FIRST FIRING'S DEFECT AND THE M3 STRUCTURAL FACE. The first firing
(track_a_chain_20261211_164049.log, killed at 168.6 s) banked SAME-GRADE M3 finds, cycling at grade 74 without
climbing and without ever reaching M6: a structural fact the frozen prereg's M3 row had not stated (MR-2
drop-2 removes 2 and adds 2, so every M3 candidate is exactly grade k and can NEVER bank k+1). The correction,
declared in the prereg log's ADDENDUM before the re-run: M2/M3 candidates bank only when ABOVE the current
grade; M3 fires only at a grade where M1 and M2 have both exhausted, sweeps ALL drop pairs for its coverage
face (2701 of 2701 at grade 74; 3003 of 3003 at grade 78, all with candidate edges), verifies its first
reconstruction as the genuineness face (genuine = True both grades), and banks nothing. The refire1 n=12
precedent ("SAME GRADE, not above 30; exhausted for the target") is the reading the corrected loop implements.
The first firing's climb (37 -> 74, every step verified) is subsumed by the corrected firing's deterministic
ledger. Nothing left the library; what fell is the first loop's standing to bank same-grade finds (Fig 5
:52-55).

Scope line: THIS ROW IS A CORRECTION ROW ON THIS PASS'S OWN FIRST FIRING AND ON THE M3 MOVE-SET'S STRUCTURAL
GRADE ONLY; it amends no banked kernel content, no banked row's scope, and no certificate. NOT a P=NP or P!=NP
claim. P VS NP: OPEN. Circle.

**ROW CHAIN-4 (THE NO-TIGHT-PROVEN ROW):** NO TIGHT-PROVEN READING IS BANKED ANYWHERE IN THIS PASS, AND THE
TIGHTENED CLAUSE'S FOUR GUARDS ARE QUOTED AS THE BRANCH'S COMPLIANCE FACE. The tight-proven branch may fire
ONLY IF the M6 no-find carries ALL FOUR of: [T1] the exactness face (the candidate set named exactly: all
8124 one-points of SAT_14 under the exact minlist adjacency, the candidate set being every (k+1)-subset of
those one-points that is a clique in that graph, which is exactly the k-packing certificate form's candidate
set); [T2] no fallback trigger fired (the M6 path carries no heuristic fallback, no early exit, no
sample-then-extrapolate; M4/M5 skipped by pre-registration); [T3] the node count complete (named AND terminal,
completed = True, not a stopped count); [T4] the enumeration exhaustive over the candidate set (M6 COMPLETED).
The chain's one M6 completion (grade 74, 76 nodes) was a FIND, verified and banked as a sharpening; the grade-78
invocation hit its budget (17,609 nodes, completed = False) and banks a PARK. A NO-FIND FROM A TRUNCATED SEARCH
IS NOT A NO-FIND: the two-column discipline holds (the exact no-find for tightness; the named node count for a
park), and this pass's terminal row pays the park's column, not the tightness column.

Scope line: THIS ROW IS A NAMING ROW ON THE BRANCHES' GRADES ONLY: it records that no tight-proven reading
exists in this pass and what the tight branch would have required. NOT a P=NP or P!=NP claim. P VS NP: OPEN.
Circle.

**ROW CHAIN-5 (THE NEXT MOVE):** the priced queue, in the main session's order: (1) the n=14 packing lane's
above-78 face is PRICED-PARKED at 17,609 nodes: the priced re-opens are a wider M6 budget (a node/deadline
raise is a new priced loop, the main session's office) or a wider move-set than the k-packing certificate form
(unasked, unpriced here); (2) the exactness face at 14 (a banked exact minDNF would attain demand(14) exactly;
the ladder's office, unpriced here); (3) the consumption row at n = 12 / 14 stays UN-FACED until a banked exact
minDNF exists at those widths (named, priced, not silently short); (4) n=6's sterms face (a 2-term DNF;
trivial, priced); (5) the T7 contact gate [priced, NEVER ATTEMPTED]; (6) the falsifier-bearing measurements
[the 24 census; the w22 exact census]. THE ORDER IS THE MAIN SESSION'S OFFICE, not this pass's.

## 7. THE UNKNOWNS NAMED AND THE CLOSURE SEARCHED

The unknowns: (1) whether a (k+1)-packing exists above 78 at n=14 (the grade-78 enumeration did not complete;
the fact is parked, not decided; a wider budget or move-set is the priced re-open); (2) the exact minDNF at
n=12 and n=14 (unbanked in the record; the exactness face is the ladder's office); (3) the consumption row at
n=6 (the sterms face, trivial) and at n=12/14 (UN-FACED); (4) whether a certificate form OTHER than the
k-packing lane can sharpen the n=14 demand above 155 (unasked, unpriced here; the park's scope is this
certificate form and instrument, named); (5) T7's landing (the one promotion; the all-N face); (6) the 24
census and the w22 exact census (the falsifier-bearing measurements, unfired); (7) the demand side's find/check
ratio (P7) and the fractional-rung face (P6), both priced beside, untouched; (8) the certificate's compression
face (priced open); (9) the terms-to-bits exchange rate (carried unchanged, a gap for Isaiah).

The closure searched: the canonical corpus in full (instructions.txt, WATSON_Custom_GPT.md, THE_FORMULA.md,
FIGURES_TEXT.md all 15 figures + Operators + Symbols, TRAPPINGS.md, LOCAL_PRACTICE.md, CANDIDATES.md); the
governing rows (watson_track_a.md / Run 1220 + all prior appends in full); the banked outputs
(track_a_refire2_out.json: the 37-certificate, the 915-candidate reading; no packing above 37 banked anywhere);
the reused instrument (track_a_refire2.py and track_a_refire_control.py in full, the verifier and the B&B
reused verbatim); the p5 cache (n14, P-matched); the lane state (0 lean/lake processes). No world leg opened:
the question is record-internal; re-fetching would duplicate the same evidence pool (Fig 8 :49-50).

Disciplines held: the pre-registration frozen before any compute (C2), with the one declared ADDENDUM appended
and marked; SEARCHED asked first (A3); never average (A4); nothing self-scores (A5), the banked parse, the
exact adjacency and the budget state being the grounds; the mode stated (A7); one well-formed question per
loop (the terminal face), split per grade at the readings; direction checked (C2: the falsifiers, the branch
table and the tightened T1-T4 clause frozen first); every row carries the scope line; the Lean lane untouched
[0 invocations; the lane stays FREE]; no existing watson_* file edited other than this append; no .lean file
touched; TETHER_VPVNP_TRANSFER_RECORD.md NOT written; unique logs track_a_chain_*.log in Temp\opencode; no
em-dashes in this document's own prose (verbatim quotes preserved as found). NO P=NP OR P!=NP CLAIM ANYWHERE.
No all-N statement. T7 never attempted. P VS NP: OPEN. Circle.
