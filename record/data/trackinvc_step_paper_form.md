# B5C - THE CORRECTED INVARIANT'S STEP ARGUMENT: the paper-form (banked at the salvage run 383; the n=16 sweep in flight)
## the step from rung s to rung s+1 over MIXED anticheckers - the body's deepest open work

**Provenance:** Block5.lean's refutation (`trackInv_ge_one_false`: the all-any term kills the
banked all-SAT `TrackInv s` for every s >= 1) and its repair (`TrackInvC`, the all-SAT clause
dropped; `trackInvC_one` CLOSES rung one via Solution.lean's `receipt_general` + the
length-mismatch route `termSat_len_ne`); Block4.lean's `one_step` wiring (C1 separation + C2
label + C3 dual mass, kernel-checked); the run-383 salvage (`rung_n16_salvage.json`: the
WITNESS rows at s = 14..19, the nu* progression, the tower + OFF-ball supports).
**TOY-INVARIANT WORK ONLY: this is the toy encoding's certificate algebra (satOfBits / dnfVal /
termSat / Lit / covers over fixed-width Bool lists). It is NOT a complexity claim. There is NO
P = NP and NO P != NP claim of any kind here or downstream. All models, frames and conjectures
below are FILTERS - instruments for reading the receipts and the sweep, never claims about SAT.**

---

## 1. THE TARGET

> `forall s : Nat, TrackInvC s` - the corrected closure.

The banked loop-closure target `TrackInv` is not open, it is REFUTED (`trackInv_ge_one_false`,
`not_trackInv_all`): for s >= 1 the uniformity clause forces every point to length n, and the
1-term all-any DNF `List.replicate n Lit.any` evaluates TRUE on every uniform point, so no
all-SAT certificate can resist it (padded with s-1 empty terms). The receipts never had that
shape: Receipt8 / `receipt_general` use MIXED ON/OFF anticheckers (A8 contains the FALSE point
`bitsOf 8 0`), with resistance semantics "every pattern errs on SOME point of the set". Dropping
the all-SAT clause gives:

```
TrackInvC s := exists n cert,
  (uniform: every a in cert has length n) /\ MutuallySep cert /\
  (resistance: every terms-list with terms.length = s errs on some a in cert,
   i.e. dnfVal terms a <> satOfBits a)
```

Proven floor: `trackInv_zero` (rung 0, the singleton NOT-FALSE point) and `trackInvC_one`
(rung 1, the canonical 3-point antichecker at n = 4). The open work is THE STEP: rung s to
rung s+1, for all s. In this artifact the step is proven only at fixed widths (Rung2.lean's
`ReceiptRung2` at n = 8, Rung5.lean's `ReceiptRung5`), never for all s.

## 2. THE OBSTACLE (the exact gap in the one_step wiring)

Given a TrackInvC-s certificate `cert`, the step must produce a point p such that
`cert ++ [p]` is a TrackInvC-(s+1) certificate. Two halves:

- **(a) separation - DONE.** `one_step`'s c1 is kernel-checked: `offSeparated_of_ne` derives
  p's OFF-separation from every b in cert from mere `p <> b` (distinct Bool-lists differ at
  some index), and `sep_extend_last` lifts it across the append. C1 costs nothing but `p not in cert`.
- **(b) resistance upgrade - NOT CARRIED, and not carryable by `ExtConcls` as stated.**
  `ExtConcls` is exactly (c1 separation, c2 `satOfBits p = true`, c3 dual mass) - it says
  NOTHING about (s+1)-term DNFs. And the dual-mass half is not the blocker at all:
  `dualMass` is the plain weight sum, so `certHyps_of_mem` / `hext_of_mem` (Block5, kernel-
  checked) satisfy p3 / hext for ANY distinct SAT point p via one point carrying weight s+1
  (then s+2). One_step fires for any such p.

**Why (b) is the real content - the selection argument's forcing shape.** Write an
(s+1)-term DNF as `t :: rest` (rest has s terms) and the errs-set on cert as
`E(rest) = {a in cert | dnfVal rest a <> satOfBits a}`. The rung-s resistance clause says
`E(rest)` is NONEMPTY for every s-term rest. But `dnfVal (t :: rest) a = termSat t a ||
dnfVal rest a`, so a single new term t can REPAIR cert's erring points: the pair (rest, t)
defeats cert outright iff

  (F) `termSat t a = satOfBits a` for every `a in E(rest)`  (t covers the errs-set's labels),

and then the extended certificate fails on `t :: rest` UNLESS p errs on it. So the step's
obligation is: pick p such that for EVERY (rest, t) satisfying (F), the point p
misclassifies `t :: rest`. The old certificate's guarantee (every errs-set nonempty) is
strictly weaker than what the new point must witness: the new point must WITNESS some
(s+1)-term DNF that the old certificate could not - exactly the DNFs that repair their own
errs-set. No clause of `ExtConcls` sees E(rest), which is why one_step cannot route (b).
**Also an honest shape-mismatch:** the data's A-set grows by MORE than one point per rung
(105 -> 123 -> 129 -> 144 -> 148 -> 151), while `one_step` extends by a single p. Either the
step iterates (but intermediate sets need NOT resist (s+1)-DNFs, so iteration needs a
strengthened intermediate invariant) or the step must be re-cut as a batch lemma. State this
at formalization time; do not silently assume the one-point shape.

## 3. THE SELECTION ARGUMENT (both routes, developed as far as honestly possible)

**Route A (the LP-side).** Read the rung-s antichecker's ON/OFF labels as a cover LP: the
minimum number of terms whose DNF is correct on cert (ON points covered, OFF points avoided).
nu*(s) = its fractional optimum. The step's premise would be: the (s+1)-rung's stall means
s < nu* < s+1, so no integer s-cover exists, and the new point enters from the errs-set of
every integer s-cover - the greedy loop's A-set growth IS the empirical E-set evolution
(the salvage's on/off columns: ON 24 -> 26 -> 28 -> 29 -> 30 -> 31, OFF 81 -> 97 -> 101 ->
115 -> 118 -> 120 across s = 14..19). **Honest limit, forced by the data: the strictly-
between premise holds ONLY at s = 14 (nu* = 14.5). From s = 15 the rungs are INTEGRAL:
nu* = s + 1 exactly (16.0, 17, 18, 19, 20). At an integral rung the LP gives no gap to
exploit - an s-term cover still does not exist (min = s+1), but the failure is by a FULL
unit, not a half, and the selection's existence must then come from structure, not from
fractionality. Route A survives as (i) the mechanism at fractional rungs (the s=14-type
stall, the B2 stall-characterization's home) and (ii) the instrument: nu*, A_size, on, off
are its observables and the falsifiers' keys.

**Route B (the combinatorial side).** The kernel-proven prototypes all have one shape: a
small set of points arranged so no pattern can be correct on all of them at the given term
budget. `receipt_general` (all widths k+4): the three canonical points `0100` / `0000` /
`1000` plus the length-mismatch route (`termSat_len_ne`) - a term either matches at some
head literal (contradicting one point's bit) or mismatches in length (the ON point `0100`
errs). `ReceiptRung2` (n = 8): any subcube covering both ON points must leave bit 1 free,
and then it contains the OFF point - the geometric forcing. The salvage's supports state
the general shape literally: the **1010101...-tower family** (the ON skeleton:
`1010100000000000`, `1010101010000000`, `1010101010100100`, `1010101010101000`, ... tower
prefixes with tail decorations) with the **OFF-ball around them** (the OFF points dominate
every A-set: 77-80 percent). The forcing: an alternating tower makes any single term that
agrees with the tower's new tip leave a free bit, and that free bit lands in the ball - so
the term that repairs the tower errs on the ball, and the term that avoids the ball
mismatches the tip. The support count grows +1 per rung from s = 15 (16 -> 17 -> 18 -> 19
-> 20): each rung's new point carries non-zero dual weight, and the ON count grows +1 per
rung from s = 16 (28 -> 29 -> 30 -> 31) - the new tower-tip per rung.

**Verdict: which route the n=16 data supports.** The data supports Route B carrying the
proof-load, with Route A as its instrument and as the fractional-rung mechanism. Three
reasons: (1) the integral nu* from s = 15 removes Route A's strictly-between premise at
exactly the rungs the sweep tests (s = 16..24); (2) the supports' shape is literally the
tower + OFF-ball - the B-side certificate; (3) the B-side already has kernel-checked
prototypes (`receipt_general`, `receipt8`/`ReceiptRung2`) to generalize from, while the
A-side's Lean work (the complementary-slackness machinery) is the body's known-deepest
block and is not needed where the gap is integral. The two routes meet at one claim, the
step's central conjecture: **the (s+1)-rung's entering point is an OFF point from the ball
adjacent to the tower's new tip** (per the data: OFF grows every rung, ON grows +1). This
is a FILTER-conjecture, falsifier-keyed in section 5, not a theorem.

## 4. WHAT THE EMPIRICAL DATA CONSTRAINS (the compatibility conditions)

The step argument must be compatible with ALL of the following; each is a hard constraint
on any candidate construction:

- **The depth law is NON-MONOTONIC:** tau_lit(3) = 1, tau_lit(4) = 5, tau_lit(5) = 4. No
  monotone depth law may be assumed inside the step; the step must be stated per-rung from
  cert's structure, never as a law that predicts the next rung's difficulty from s alone.
- **The island-start datum:** s0(16) = 14 (the n = 16 island's first WITNESS rung sits at
  14, falsifying the simple near-linear law). So the step cannot lean on "the island
  starts where the law says"; the base certificate's provenance is empirical per width,
  and the step's obligation starts from whatever cert the instrument hands it.
- **The nu* progression:** 14.5 at s = 14 (the one fractional stall), then 16, 17, 18, 19,
  20 - the +1-per-rung pattern RE-ESTABLISHED from s = 15. Compatibility: the step's
  dual-mass bookkeeping must work at BOTH integral and fractional rungs. The kernel side
  already does (`hext_of_mem` fires at any rung); the honest side must not claim the
  half-rung mechanism where the data shows integrality. Route A is invoked only under an
  explicitly fractional hypothesis (nu* = s + 1/2), never by default.
- **The mixed-set structure is the point:** every WITNESS row is mixed (ON and OFF both
  nonzero, OFF dominant). Any step construction that produces an all-ON or all-OFF
  certificate is incompatible with the data and re-opens the all-any refutation on the
  OFF side (an all-OFF set is killed by the all-zero term the same way). The uniform-
  length clause must also be preserved: every entering point has length n = 16 in the data.

## 5. THE FALSIFIERS (pre-registered, keyed to the sweep's JSONL fields: s, verdict, nu, s_ref, A_size, on, off)

- **F1 (the existence falsifier): a COLLAPSE row.** `verdict == "COLLAPSE"` at any s in
  16..24 kills the step at that rung outright - the (s+1)-term DNF correct on cert exists,
  so no entering point can witness it. The finding becomes the corrected invariant's
  precise upper limit (a banked negative, section 6).
- **F2 (the mass bookkeeping falsifier): a nu* plateau or regress.** `nu(s+1) <= nu(s)` -
  the +1-per-rung pattern broken; in particular `nu(s) <= s` at a WITNESS row would be
  internally inconsistent with rung s's own resistance clause (an s-cover would exist) and
  flags an instrument bug before it flags a math failure.
- **F3 (the ball-structure falsifier): the OFF-ball degenerating.** `off / A_size`
  collapsing far below the observed 0.77-0.80 band, or `off(s+1) == off(s)` (the ball
  stops growing while ON grows) - the central conjecture's entering-OFF-point premise dies.
- **F4 (the tip falsifier): the ON count jumping.** `on(s+1) - on(s) >= 2` twice in a row
  (the observed law is +1 from s = 16) - the one-tip-per-rung forcing shape is wrong.
- **F5 (the reference falsifier): `s_ref != s`** on any verdict row - the rung labeling
  drifted; every downstream reading is void until re-run.
- **F6 (the support falsifier): the support count failing to grow.** The per-rung support
  count (non-zero dual weight) stuck or shrinking across s = 16..24 (observed: 17 -> 18 ->
  19 -> 20) - the entering point carries no weight, so even the trivially-satisfiable
  mass half loses its honest witness and the selection has no LP-visible footprint.

Any one of F1-F6 fires: the step argument as shaped here is falsified, and the paper-form
records which filter caught it. F2/F5 firing first means re-instrument, not re-theorize.

## 6. THE COST ESTIMATE AND THE HONEST BOUNDARY

- **The formalization load:** the selection predicate (E(rest), condition (F), the entering-
  point obligation) on the B0/B1b structures; the resistance-transfer lemma (rung s's clause
  + (F)-dodging p implies rung s+1's clause); the batch-vs-iterate decision from section 2;
  the tower + OFF-ball existence lemma at n = 16 (empirically guided, then either proven for
  the explicit family or left as the artifact's fixed-width receipt). **Est.: 4-6 sessions**
  (the resistance transfer is the deepest half; C1/C2/C3 ride the existing kernel-checked
  wiring for free).
- **If the step FAILS:** the finding is the corrected invariant's PRECISE LIMIT - the
  largest S with `TrackInvC S` provable (rung one closed by `trackInvC_one`; the sweep's
  WITNESS rows give the empirical floor to s = 19 pending kernel lift), plus the falsifier
  that fired. That is a banked negative of exactly the same honesty class as the banked
  TrackInv refutation: the invariant's boundary, stated with the exact rung and the exact
  certificate family that breaks it. Nothing downstream consumes an unproven step; the
  corrected closure stands or falls rung by rung, and the record says which.

*The circle is unchanged. Toy-invariant work only - no P vs NP claim anywhere, and every
model, frame and conjecture above is a FILTER on the receipts and the sweep, not a claim
about SAT.*
