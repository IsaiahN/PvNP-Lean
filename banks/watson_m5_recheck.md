# WATSON RUN: THE M5 RE-CHECK - THE SHIFT FAMILY'S CONFIGURATION ENUMERATION AGAINST THE EVEN CLAUSE (Run 1123's sharpened question, the Python side first)

Mode: grounded (the tag semantics are read at source in the landed modules
SeamDonTagM1/M2/M3/M4.lean and SeamCoverage.lean; the Python mirror is the
landed `parseLenF`'s byte-faithful transcription, the same mirror class the
M4 window decide was checked against; the kernel is the arbiter record-side).
Date: 2026-12-10. Fired as the uniform programme's M5 pass under the standing
delegation (Run 1055), per Run 1123's recommendation, with Run 1082/1099's
holding constraint honored: THE PYTHON-SIDE RE-CHECK COMES FIRST.

DECIDES:     if SOME shift-family configuration produces a DonEven or DonLocal at any position of the window's single even-less carrier 111001000 (or of its shift family / its configuration's population at the probe width) -> the revised even-clause certificate EXISTS in the family and M5's Lean enumeration proceeds with the serving configuration named; if NO configuration serves -> the even clause's certificate is RESTRUCTURALLY DIFFERENT (a new certificate class is needed, not a configuration shift) and M5's enumeration prices the new class instead; if the probe census finds MORE even-less carriers at deeper widths -> the population's growth is named per configuration class. The three branches are distinct acts; the re-check is worth its minutes.
HOURS:       Stage 1 (the Python re-check): minutes-class, one script, one log, one JSON bank; the scope is ONE carrier's configuration space at the window plus the 2^10 (and, if minutes-class, 2^11) census probe. Stage 2 (the Lean side): one serial build of the new module SeamDonTagM5.lean (the mint's call: a new module importing SeamDonTagM4, the M4 module byte-untouched), the axiom audit over its landed names, minutes-to-tens-of-minutes class per the M4 build precedent (builds 1..8 + the fresh build, 2026-12-10 12:11..13:18). The two currencies are held apart: bits (the JSON bank, the decide loads) never sum with sessions (the script run, the build).
PRIOR CASE:  Run 1082 (the scoping run: the DonTag family + M1-M5 priced; M5 staged behind its Python-side re-check); Runs 1099/1100/1103 (M1/M2/M3 landed; Run 1099's finding (b): the even-tag landing needs the second child's exact fit; Run 1100's swapEvenOdd_counter: the even-onto-odd route's necessity kernel-verified); Run 1123 (M4 landed: the window decide's finding - Carried and the odd clause hold at the WHOLE window 2^5..2^9, the EVEN/LOCAL clause refuted at EXACTLY ONE carrier, 111001000 at n = 9, kernel-verified per position; the six or-shift configurations spot-checked at the frontier: the flip at 2 REJECTED, at 3 UNPARSEABLE; M5 HELD behind this re-check). Run 935's configuration table (seamcov_ground_out.json: the residual's six root|vars classes or|0, or|2, or|3, not|0, not|2, not|3, the 693 shift-only carriers). ANALOGUE: none taken as an import (record-internal, the mask-aware precedent's lesson already consumed at Run 1082 loop 8; nothing new imported here).
LIMIT:       at the probe widths (2^10, 2^11) the census cost is flat-minutes (the parser is linear-ish per string, the string count doubles per width); the general-carry residue (every n >= 5) stays STAGED - nothing here discharges the SeamObligation; no P=NP or P!=NP claim; the filters remain filters; s = 8, 9, 10 remain CONSTANTS on the certified-tier side; this run touches neither the certified generator nor any existing watson_*/posts/Lean file.

## THE C2 PRE-REGISTRATION (stated before the script runs)

THE ONE WELL-FORMED QUESTION (entering from Run 1123's residual): the window
decide settled that the strengthened hypothesis's EVEN clause (exists p,
DonEven s p OR DonLocal s p) is refuted at exactly ONE window carrier,
111001000 = O(Form.fls, Form.neg Form.fls) at n = 9, an or-root over an
even-less first child (kernel-verified: seamZ's analogue datum
`seamZ_m4_w1_no_even_local` names the same shape at the frontier). Run 1123
sharpened M5's held question: DOES ANY REVISED EVEN-CLAUSE CERTIFICATE (the
shift family's six configurations OR A NEW ONE) COVER THE OR-ROOTS OVER
EVEN-LESS CHILDREN - or is the even clause's certificate class
RESTRUCTURALLY DIFFERENT?

THE METHOD, STAGE 1 (pre-registered):
1. THE MIRROR: the landed `parseLenF`/`satF`/`flipAt`/`DonEven`/`DonOdd`/
   `DonLocal` semantics transcribed byte-faithfully (the M4 mirror class,
   `m4_tagmirror.py`'s parser reused verbatim; the profile function extended
   to return PER-POSITION tag classes, not just first-hits).
2. THE TARGET: the even-less carrier 111001000 (accepted, Carried, odd-tagged
   at 0, no DonEven and no DonLocal at any of its 9 positions per the kernel).
3. THE SIX CONFIGURATIONS (Run 935's table, root|vars classes of the
   residual): or|0, or|2, or|3, not|0, not|2, not|3. Per configuration: the
   configuration's named routes over the landed machinery (the kit flips
   U6/U10/U3/U4/U8/U2s/U5chain at their head positions; U1 trailing at or
   past the consumed span; shift_or_to_not at 1 for 11-heads whose drop-2
   tail parses UNSAT; shift_not_to_and at 1 for 100-heads whose drop-3 tail
   splits into witness-sharing children; the child-internal flips inside the
   consumed spans) enumerated AT 111001000: each route's firing positions and
   the TAG CLASS each fired route's flip carries (even / local / odd /
   rejected). VERDICT PER CONFIGURATION: SERVES iff some route the
   configuration names fires AND its flip carries DonEven or DonLocal at
   111001000; else DOES-NOT-SERVE. Never averaged (Fig 1 :19).
4. THE SHIFT FAMILY of the target: (i) the target's own shift routes' flips
   (the re-compositions: 101001000-class) and their even/local status; (ii)
   the target's configuration class (or|0 with an F-leaf first child) at the
   probe widths: does ANY member of the class carry DonEven/DonLocal at any
   position (the class-level servability); (iii) the class's growth.
5. THE CENSUS PROBE: the EVEN-LESS population (accepted AND no DonEven AND
   no DonLocal at any position - exactly `evenClauseB s = false` over
   accepted carriers, the M4 checker's own class) at n = 5..10 exhaustively
   (2^5..2^10 = 2,064 strings, minutes-class), and at n = 11 (2,048 strings)
   if minutes-class. Per width: the count, the carriers named when small,
   each carrier's root|vars configuration class, the Carried status and the
   odd clause's status per carrier. OUTCOME (c)'s datum: the growth named.
6. THE OUTCOME SPACE (pre-registered, three branches):
   (a) SOME configuration serves -> the revised certificate EXISTS in the
       family; M5's Lean enumeration proceeds with the serving configuration
       named (the Lean stage lands the end-to-end instance at it).
   (b) NO configuration serves -> the even clause's certificate is
       RESTRUCTURALLY DIFFERENT: the family cannot serve it; the revised
       certificate is a NEW certificate class; M5's enumeration prices the
       new class instead (the Lean stage lands the new class's SPEC as
       definitions + kernel-verified instances + the census decides, with
       the new proof content PRICED, not pretended).
   (c) the census finds MORE even-less carriers at deeper widths -> the
       population's growth named per configuration class (folded into (a) or
       (b), whichever the routes' verdicts force).
7. THE FALSIFIER of the mirror itself: the mirror's tag profile at the window
   must reproduce the kernel-verified M4 decide row exactly (evenFailCount
   0,0,0,0,1 with the single carrier 111001000; the odd clause 0 failures;
   Carried 0 failures at 5..9). A mirror disagreement kills the run BEFORE
   any verdict (the ground-truth-first discipline: the kernel is the anchor,
   Fig 2 :29-30).
8. THE KERNEL-SETTLED SLICE, honored: the even/local absence AT 111001000's
   nine positions is ALREADY kernel-verified (M4's
   `window_even_local_fail`). The re-check does NOT re-litigate that slice;
   its Python enumeration CONFIRMS the anchor (falsifier 7) and extends the
   census BEYOND it (the probe widths, the configuration classes, the shift
   family) - the extension is the run's new ground.

THE METHOD, STAGE 2 (pre-registered, conditional): ONE serial Lean build of
the NEW module `LeanReceipts/LeanReceipts/SeamDonTagM5.lean` importing
`LeanReceipts.SeamDonTagM4` (imports first; the M4 module byte-untouched; no
PowerShell patching of .lean files - Python byte-level only, BOMs stripped if
any appear). Under (a): the serving configuration's end-to-end instance.
Under (b): the new certificate class's SPEC (definitions + the named class +
kernel-verified instances + the census decides at the probe widths the
decide-class supports) and the new proof content PRICED as sessions. The
certified norm everywhere: no sorry/admit/native_decide; the axiom trio or
leaner; no NEW Mathlib proof content; maxRecDepth 5000000 +
maxHeartbeats 100000000 at file level (the decide-heavy norm); the build log
m5_assembly_*.log unique in Temp\opencode; the olean landing verified BY THE
OLEAN (the .lake build artifact's timestamp + the axiom audit's exit).

THE BANKS: this file (the pre-registration + the verdict), the JSON
m5_recheck_out.json, the script, the log m5_recheck_*.log (all at
C:\Users\Admin\Desktop\decode\ except the log), the Lean module at
LeanReceipts\LeanReceipts\. NO TETHER_VPVNP_TRANSFER_RECORD.md write (the
main session stamps). No existing watson_*/posts file edited.

---

## THE VERDICT (appended after the run; the pre-registration above is frozen)

### THE ANCHOR CHECK (falsifier 7): PASSED

The mirror reproduces the kernel-verified M4 decide row byte-exactly: the
window 5..9 mirror gives (carryfail, oddfail, evenfail) = (0,0,0), (0,0,0),
(0,0,0), (0,0,0), (0,0,1) with the single even-less carrier 111001000 at
n = 9 - the kernel row `evenFailCount_5..9` and `window_even_local_fail`
confirmed Python-side. The extension ground is banked on the same mirror.

### THE SIX-CONFIGURATION VERDICT AT 111001000: NO CONFIGURATION SERVES (outcome (b) at the target)

Per configuration, the routes the landed machinery names, fired at
111001000, with the TAG CLASS each fired flip carries (the mirror's
per-position profile; never averaged):

| configuration | applicable | shift route fires? | fired routes and tags | verdict |
|---|---|---|---|---|
| or|0 (the target's own class) | yes | NO - the drop-2 tail `1001000` parses `(neg fls, 4)`, SAT: `shift_or_to_not`'s antecedent (UNSAT tail) FAILS | U6@0: odd; childflip@3: rejected; childflip@4: odd; childflip@5..8: rejected | DOES-NOT-SERVE |
| or|2 | no | same non-firing | U6@0: odd; childflip@4: odd | DOES-NOT-SERVE |
| or|3 | no | same non-firing | U6@0: odd; childflip@4: odd | DOES-NOT-SERVE |
| not|0 | no | n/a (11-head, not a 100-head) | childflip@4: odd | DOES-NOT-SERVE |
| not|2 | no | n/a | childflip@4: odd | DOES-NOT-SERVE |
| not|3 | no | n/a | childflip@4: odd | DOES-NOT-SERVE |

THE STRUCTURAL FINDING (sharper than Run 1123's spot-check): at 111001000
the shift family's representative route does not even FIRE - the
`shift_or_to_not` route needs the drop-2 tail to parse UNSAT, and
111001000's drop-2 tail `1001000` parses to `(neg fls, 4)`, which is SAT
(the frontier carrier seamZ = 111100000 has the drop-2 tail
`100000` = `(conj (neg fls) fls), 7`, UNSAT: the route fires THERE and its
flip is the landed `seamZ_even_1` DonEven). The two routes that DO fire at
the target (U6 at 0, the child-internal flip at 4) both land ODD tags. The
kernel-verified per-position slice (`window_even_local_fail`: no DonEven
and no DonLocal at any of the 9 positions) is thereby explained
structurally: every accepted flip of the target re-parses NON-EXACT-FIT
(the shift re-composition `101001000` consumes 6 of 9; the child-1 flips
change the consumed span; the head flips change the root), so the EVEN tag
(exact fit + SAT) is unavailable at EVERY position, and the LOCAL tag
(parse untouched) is unavailable at every position (every accepted flip
changes the form or the consumed span). Run 1123's spot-check rows (the
flip at 2 REJECTED, at 3 UNPARSEABLE) are confirmed as positions 2 and 3
of the same profile.

### THE SHIFT FAMILY'S THREE SLICES AT THE TARGET

1. slice (i), the re-compositions: the target's own or-class routes name
   seven positions (0..8); their flip tags: odd at 0, rejected at 3,
   odd at 4, rejected at 5..8. NO even, NO local. The shift route itself
   does not fire (above).
2. slice (ii), the configuration class O(F, .) exact-fit at the probe
   widths: class size 1 at n = 9 (the target, UNSERVED), size 2 at n = 10
   (1110010010 = O(F, neg va) and 1110010011 = O(F, neg vb): BOTH
   EVEN-SERVED), size 0 at n = 11. THE CLASS IS NOT UNIFORMLY UNSERVED:
   at n = 10 the class members' even clause is served by CHILD-2'S TWIN
   FLIP - the DonEven of `w2 = 10010` at its last position (the twin flip
   `10010 -> 10011` re-parses exact-fit SAT: `(neg vb, 5)`), landing the
   PARENT's even tag at offset 3 + 2 + 4 = 9. The or-step's donation
   route has a SECOND SIDE (child-2's donation), which the landed
   `spec_or_exact` does not consume (its `hdon` reads child-1 only):
   the named NEW bookkeeping route.
3. slice (iii), the shifted strings: EMPTY - the target generates no shift
   re-composition at all (its shift route does not fire).

### THE CENSUS PROBE (outcome (c)'s datum): the even-less population at 2^5..2^11

| n | accepted | even-less | the even-less carriers (conf, carried, odd, ncs) |
|---|---|---|---|
| 5 | 12 | 0 | - |
| 6 | 24 | 0 | - |
| 7 | 50 | 0 | - |
| 8 | 105 | 0 | - |
| 9 | 224 | 1 | 111001000 (or\|0, carried, odd, ncs [0,1,4]) |
| 10 | 468 | 0 | - |
| 11 | 962 | 1 | 10110100000 (not\|0, carried, odd, ncs [2,3,5]) |

THE GROWTH FINDING: the population does NOT grow monotonically in the
probed range - it is a SPARSE class of isolated 0-VAR exact-fit carriers
(one or-root at n = 9, one not-root at n = 11, ZERO at n = 10), not a
structural family at every width. Both probed instances are Carried and
carry the odd clause (the M4 kernel row's own shape). The Carried and
odd-clause universality extends Python-side to the probe: carryfail 0 and
oddfail 0 at n = 10 (468 accepted) and n = 11 (962 accepted),
matching the kernel's 5..9 row.### THE OUTCOME: (b), with (c)'s datum folded in

NO configuration of the shift family serves the even clause at the target
(the re-check's pre-registered branch (b)); the census shows the even-less
class SPARSE (1, 0, 1 at 9, 10, 11), not growing, inside the probe. THE
EVEN CLAUSE'S CERTIFICATE IS RESTRUCTURALLY DIFFERENT: the corrected
certificate is NOT a configuration shift and NOT a new DonTag constructor
on the failing carriers - at an even-less carrier the clause is FALSE, so
no certificate of the DonTag family can serve it. The revised certificate
class has THREE named members (the M5 pricing):

1. THE CORRECTED PER-CARRIER BODY: the even clause becomes the
   disjunction (even-clause OR EVEN-LESS s), with EvenLess the named,
   decidable, SPARSE class (the census's population). The SeamObligation
   itself (Carried) NEVER consumed the even clause (Run 1123's datum,
   unchanged): the even clause was donation bookkeeping for the or-step,
   and the revised body keeps that bookkeeping honest by excepting the
   named class.
2. THE SECOND-SIDE OR-STEP ROUTE (the new bookkeeping lemma): from
   child-2's even/local donation the exact-fit or-root's even tag lands
   at offset 3 + k + j2 (the mirror of `spec_or_exact`'s child-1 route,
   consuming `por_flip`'s right disjunct's side). The data shows this
   route is what serves the O(F, .) class at n = 10.
3. THE EVEN-LESS CLASS'S ROUTE AT THE OR-ROOT: the parents whose child-1
   is even-less are themselves 0-var or/not-root shapes carried by the
   closed-class kit without consuming a donation (the frontier's own
   datum: seamZ is Carried with its even clause served by the shift; the
   target is Carried with NO even clause). The general form is priced
   with the collision residue (Run 1100/1123's), not resolved here.

### THE HONEST RESIDUE (what this re-check does NOT cover)

- The even-less class's behaviour at widths >= 12: UNMEASURED (the probe
  stopped at 2^11 per the pre-registration; the class's growth at infinity
  is open - sparse in 5..11 is a datum, not a theorem).
- The n = 11 instance (10110100000, not|0) is Python-banked on the
  anchor-checked mirror; its kernel landing (an 11-position refutation in
  the `window_even_local_fail` class) is priced, not landed here.
- The second-side route's GENERAL lemma is priced and its spec stated; its
  instance at 1110010010 is kernel-landed (Stage 2).
- The general carry (the SeamObligation, every n >= 5) stays STAGED;
  nothing here discharges it. NO P=NP OR P!=NP CLAIM; the filters remain
  filters.

---

## STAGE 2: THE LEAN LANDING (SeamDonTagM5.lean, the mint's call: a NEW module)

THE MINT'S CALL: a new module `LeanReceipts/LeanReceipts/SeamDonTagM5.lean`
importing `LeanReceipts.SeamDonTagM4`; the M1-M4 modules and
SeamCoverage.lean byte-untouched (the file table's timestamps are their own
landing times; nothing existing edited). The certified norm throughout: no
sorry/admit/native_decide anywhere; no NEW Mathlib proof content; the new
glue (`flipAt_111_split_right`) is bookkeeping over the landed
`flipAt_append_ge`; the route composes the landed `parseLen_append`,
`drop_append_of_le`, `parseLen_commit_disj_drop`, `satF_disj_of_right`,
`satOfBits_eq_satF`, `flipAt_length`; the decides extend the landed
windowCheck class. maxRecDepth 5000000 + maxHeartbeats 100000000 at file
level (the decide-heavy norm). Serial builds: ONE lean lane, three build
invocations (m5_assembly_20261210_build1..3.log, unique in Temp\opencode;
builds 1-2 were the lane's own error-fix iterations, build 3 GREEN).

THE BUILD: `lake +leanprover/lean4:v4.36.0 build LeanReceipts.SeamDonTagM5`
- Build completed successfully (6383 jobs), build 3 log, no errors.
- THE OLEAN: `.lake/build/lib/lean/LeanReceipts/SeamDonTagM5.olean`, 180,872
  bytes, landed 12/10/2026 1:54:32 PM (verified by the artifact, not by the
  exit code).

WHAT LANDED (15 kernel-checked names; the revised certificate's class and
its first route are THEOREMS, not prose):

1. `EvenLess`, `SeamSpecBodyR` (definitions: the named even-less class and
   the corrected per-carrier body).
2. `window_even_less_instance`, `window_even_less_body`: the window
   carrier 111001000 is even-less (M4's `window_even_local_fail`
   re-wrapped) and its revised body holds end to end.
3. `seamZ_not_even_less`: the frontier is NOT even-less (its even clause
   is served by the landed shift witness at 1) - the Run 1099/1100/1103/
   1123 kernel-verified statuses stay consistent.
4. `flipAt_111_split_right` + `spec_or_exact_right`: THE SECOND-SIDE
   OR-STEP ROUTE, LANDED - from child-2's even/local donation the
   exact-fit or-root's even tag lands at offset `3 + k + j2` (the mirror
   of M4's `spec_or_exact`, whose `hdon` reads the first child only).
5. The census decides at the probe widths: `carryCheck_10`, `oddCheck_10`,
   `evenFailCount_10` (= 0: the even-less class EMPTY at 10),
   `evenFailCount_11` (= 1: exactly one member at 11), and
   `seam_carry_odd_window_10` (the window's consumable form extended to
   width 10).
6. `m5_even_right_instance` (the twin flip at position 9 of 1110010010,
   kernel-verified), `m5_revised_body_or10` (the instance's revised body
   end to end), `m5_route_fires_or10` (the route fires end to end at the
   named parameters and agrees with the instance).

THE AXIOM AUDIT (the #print axioms block in the module, build 3 log):

| name | axioms |
|---|---|
| EvenLess, SeamSpecBodyR | [propext] |
| window_even_less_instance | [propext, Quot.sound] |
| window_even_less_body, seamZ_not_even_less | [propext, Classical.choice, Quot.sound] |
| flipAt_111_split_right | [propext, Quot.sound] |
| spec_or_exact_right | [propext, Classical.choice, Quot.sound] |
| carryCheck_10, oddCheck_10, evenFailCount_10, evenFailCount_11, m5_even_right_instance | [propext] |
| seam_carry_odd_window_10, m5_revised_body_or10, m5_route_fires_or10 | [propext, Classical.choice, Quot.sound] |

The standard trio or leaner at EVERY name; NO sorryAx; NO native_decide.
(The Classical.choice entries are inherited from the consumed landed
machinery - `window_fail_carried`, `seam_carry_odd_window`, M2's swap
lemmas - the Run 1065/M4 class, not minted here.)

## THE GATES

- THE BUILD GREEN + THE OLEAN LANDED: PASSED (the artifact's timestamp +
  size; the build log's 6383 jobs).
- THE AXIOM AUDIT: PASSED (the table above; no sorryAx anywhere in the
  module's audit block, checked against the log).
- THE SEAMZ CONSISTENCY: PASSED (`seamZ_not_even_less` lands the frontier's
  served status; nothing contradicts the kernel-verified Run 1099/1100/
  1103/1123 statuses; M4's modules byte-untouched).
- THE HONEST RESIDUE: updated by the landing: the second-side route is now
  LANDED (was priced); the corrected shape's pricing is: the revised body
  (landed as a definition) + the second-side route (landed as a theorem) +
  the even-less class's routes (priced: the general even-less-class
  lemma - why the class's members carry NO even/local at ANY position, the
  `window_even_local_fail` generalization - and the 11-position kernel
  refutation of the n = 11 carrier, both session-class); the widths >= 12
  census UNMEASURED; the general carry STAGED.

## THE MIRROR ERRATUM (the anchor-check discipline's own catch, recorded)

The first mirror draft computed the three tag bits as a shadowed if/elif
chain (an accepted flip was labelled 'even' OR 'local' OR 'odd', first hit
only), but the landed checkers are INDEPENDENT: tagEvenB, tagLocalB and
tagOddB are separate Bool checkers, and one flip can carry SEVERAL tags at
once (the frontier's position 1 is even AND odd, the landed
`seamZ_even_1` + its non-tautology status). The shadowing corrupted only
the odd-clause reporting (the even-less census was never affected - the
'even'/'local' tests were first and shadowed nothing). It was caught
twice: the strict re-check against the kernel's `oddCheck_5..9` row
flagged the mismatch (2,0,2,1,2 vs the kernel's zeros), and a loose
strict-odd scan at 10/11 produced two apparent failures
(10101010010/10101010011, the neg^4 towers) that vanish under the
independent tags - position 10 of both towers is even AND odd (the twin
flip `...010 -> ...011` re-parses exact-fit SAT to `neg vb`/`neg va`,
which is a NON-tautology). The corrected profile computes the three bits
independently; the re-run's anchor check PASSES byte-exactly and every
banked verdict (the six configurations, the three slices, the even-less
census) is UNCHANGED. The banks `m5_recheck_out.json` and
`m5_recheck_20261210_135731.log` are the corrected run's; the first run's
log (m5_recheck_20261210_133652.log) is retained as the erratum's record.
No verdict in this file rests on the shadowed reading.

## THE ONE-LINE DELTA

The even clause's certificate is RESTRUCTURALLY DIFFERENT (no shift-family
configuration serves it, the even-less class is sparse in 2^5..2^11), and
the corrected certificate is now LANDED in kernel-checked form: the
revised body `SeamSpecBodyR` (the even clause excepting the named EvenLess
class) plus the or-step's SECOND-SIDE route `spec_or_exact_right` (child-2's
donation lands the parent's even tag), with the probe's census decides at
10 (class EMPTY) and 11 (class size 1) kernel-banked.

## THE RECOMMENDATION

M5's remaining work is priced, two sessions, in dependency order: (1) the
even-less class's general lemma (every member of the named class carries
no even and no local donation at any position: the
`window_even_local_fail` generalization; its falsifier is localizable per
position class), together with the n = 11 carrier's per-position kernel
refutation; (2) the even-less class's parent route (the 0-var or/not-root
shapes carried by the closed-class kit without consuming a donation),
which folds into the collision residue Run 1100/1123 already priced. The
induction assembly's next step is the REVISED body: re-state M4's per-class
assemblies over `SeamSpecBodyR` (mechanical: each assembly's conclusion
gains the class disjunction; the or-step gains the second-side route as an
alternative `hdon` source). The census at widths >= 12 is a cheap Python
extension of the banked mirror (minutes per width) and would grow the
EvenLess population's measurement before any general claim is attempted.
NO P=NP OR P!=NP CLAIM is made or implied anywhere in this run; the
filters remain filters. Nothing here discharges the SeamObligation.


