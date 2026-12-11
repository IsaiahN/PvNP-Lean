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
