# THE SONG'S SUBSTRATE-FREE STATEMENT
## the Track Invariant's generalization, written without a substrate in it — the transcription-lemmas' target

**Status:** RECREATED DRAFT (the prior attempt was lost to the system restart; this file
recreates it, with the run-264 lag-spectrum and the run-270 T1 numbers folded in). This is
the run-243 work-item (c): the invariant without DNF in it, the circuit work's target.
**Frame provenance:** TETHER_VPVNP_TRANSFER_RECORD.md runs 223, 227, 240–247, 254, 261,
264, 270; the preservation-body sketch `record/data/trackinv_body_draft.md`; the survey's
§0 signature `record/data/layer3_restriction_survey.md`; the constraint-table
`record/data/layer3_constraints_catalog.md` §5; the T1 numbers
`record/data/layer3_t1_gate_elim_results.json`.
**Discipline:** every clause below is a HYPOTHESIS — the formal target of the
Substrate-Invariance Conjecture (run 241) — not a result. **No P vs NP claim is made or
implied anywhere in this document.**

---

## 0. THE FRAME IN ONE BREATH

The recursion-pattern is the SONG. Each substrate is an INSTRUMENT with its own
constraint-set; what the record observes is the song AS THAT INSTRUMENT CAN PLAY IT. The
invariant belongs to the composition; the transcription belongs to the instrument [run 242].
Three instruments carry the program's three mirrors [run 241]: the toy's parse-tree
encoding (the score's own page), the DNF instrument (flat, two-layer, no reuse — the
kazoo), and the circuit instrument (unrestricted fan-out and nesting — the piano). The
formal target stated by run 242: **the song's substrate-free statement plus the
per-substrate transcription lemmas.** This file is the first half of that target.

---

## 1. THE ABSTRACT VOCABULARY (the placeholders)

No DNF, no points, no cubes appear below. The abstract roles, and what each instrument
renders them as:

- **THE OBJECT.** One fixed recursively-defined classification object **O**, graded by an
  **encoding width** n ∈ ℕ (the window index). All three substrates represent the same
  object; the pattern is conjectured to belong to O, not to any representation [run 241].
- **THE BUDGET PARAMETER.** s ∈ ℕ, the rung index. The **ladder** in window n is the
  sequence of rung-verdicts as s advances: **WITNESS** (an s-budget rendering of O
  exists) or **COLLAPSE** (none exists; the least such s is the **ceiling** τ(n)).
- **THE COVER-STRUCTURE.** C_s: an s-budget member of the instrument's permitted
  attempt-family 𝒞 (what the instrument may put forward as a rendering of O). The
  attempt-family carries a stratification into **shape-classes** f — the structure
  inside a rendering that the instrument can and cannot express.
- **THE RESISTANCE OBJECT.** R_s: the dual/certificate object that witnesses a NO-verdict
  at rung s — finite, efficiently checkable against any candidate cover-structure,
  carrying an **incompatibility structure** (a pairwise "differs somewhere" relation), and
  built so that R_{s+1} extends R_s by one increment. The record's A-sets are the toy's
  resistance objects; the circuit-side candidate is a dual weight-object, not a
  locus-set (TQ-1) — the abstract role is deliberately neutral between these.
- **THE RESISTANCE MEASURE.** ν*(R_s): the least FRACTIONAL budget that meets the
  resistance object — the dual/packing value of R_s. Substrate-free reading: the
  optimal fractional cost, in budget units, of covering what R_s certifies is
  uncoverable at integral budget s.

The empirical record is a statement about the ladder's observable quantities: the
verdicts, the ν* values, the shape-class entry-budgets, and the increment sizes.

---

## 2. THE SONG, ONE PARAGRAPH

> As the budget s advances within a window n, the object's minimal renderings admit their
> shape-classes in a fixed order (S1); the resistance measure never exceeds the budget's
> next value and, where it falls short, falls short by exactly a small-denominator
> fraction, repaired on the next rung so that the growth law is preserved exactly (S2);
> each rung's resistance increment is a bounded, quantized unit whose size is flat in s
> (S3); the zones where the law renders degraded — the constraint-hits — sit at positions
> that scale with the encoding width (S4); and this entire structural content is
> conjectured to be the object's own, substrate-invariant, while every size quantity in
> it is the instrument's own (S5).

---

## 3. THE FIVE CLAUSES

Each clause: the formal-ish statement, the empirical anchors, the instantiation row per
instrument, and the transcription-lemma's form. Status tags per the survey's discipline:
[FACT] = a property of the record's data or a cited proof's structure; [HYPOTHESIS] = the
conjecture that the clause holds as stated (per-substrate or across substrates);
[UNTESTED] = no window exists to check it against yet.

---

### S1. THE FAMILY-ORDERING ARC

**Formal-ish statement (abstract).** Let 𝒞's shape-classes be stratified as
{f₁, f₂, …}. For each class f and window n, let E(n, f) = the least budget s at which
some class-f cover-structure appears among the rung-s minimal renderings. Then:

- **(S1a)** the entry-order is window-independent: for all n, the map f ↦ E(n, f)
  orders the classes by ONE fixed total order (the arc-order);
- **(S1b)** the entry-budgets take the offset form **E(n, f) = τ(n) − offset(f)**, with
  offset(f) the class's fixed offset from the ceiling — the two-track rule-candidate
  (run 245), whose mechanism-track is the representative-extraction: each class f has a
  minimal representative whose cover-need IS the entry mechanism;
- **(S1c)** the offsets are governed by the **wrapping-depth law**: the class's
  structural depth d(f, n) ~ (n − c)/2 for a window-constant c, with the classes entering
  deepest-wrapped-first and descending as the ladder advances (run 254's depth-staircase)
  — abstractly: the class's recursive definition depth relative to the window controls
  when the instrument can first render it.

**Empirical anchors [FACT, toy side]:** the arc confirmed at three windows (run 240,
instance (2)); the depth-wrapping law fit EXACTLY on the wrapper-depth sequence across
n = 10, 12, 14 (run 254); the layer-1/layer-2 coupling observed in persisted data (the
stall-rungs added zero new shape-families; the family-adding rungs ran clean — the two
sides' recursions in lockstep at n = 12) [run 241].

**Instantiation row.**

| instrument | rendering of S1 |
|---|---|
| the toy's parse-tree encoding | the E-table's own reading: shape-families = wrapper-structures over the base families (N(F), N(A(..)), N(N(O(..)))…); entry = the wrapper-depth law d(f,n) ~ (n−10)/2, deepest-first [runs 239, 244, 254] — the arc's primary record |
| the DNF instrument | the attempt-family's shape-classes = the term-architecture strata of minimal s-term covers; the arc is read through the encoding's E-table (the two sides' recursions moved in lockstep at n = 12 [run 241]); no separate DNF-side arc dataset exists — the coupling is the current evidence |
| the circuit instrument | **HONEST GAP (the survey's built-in falsifier-warning):** NO analog identified — the known toolkit acts on width/depth/size scalars, not on an ordered family arc; the closest touch is the restricted-subfunction census (Nechiporuk-type counting), which has no ordering dynamics. S1's circuit-side existence is the arc's live test [UNTESTED] |

**Transcription-lemma form (L1).** For substrate X: (i) define X's stratification of its
attempt-family into shape-classes and an entry-budget E_X(n, f); (ii) prove E_X's order
is n-independent; (iii) prove the offset form E_X(n, f) = τ_X(n) − offset_X(f), with
offset_X's order agreeing with the arc-order. The toy's per-substrate proof obligation is
the selection-correctness half of the preservation body (B3); the circuit side has no
candidate mechanism yet — that is the gap, not an oversight.

---

### S2. THE STAGGERED TRACK LAW

**Formal-ish statement (abstract).** For every measured rung s in every window n:

- **(S2a)** **the ceiling side:** ν*(R_s) ≤ s + 1 — the resistance measure never
  exceeds the budget's next value;
- **(S2b)** **the lag quantization:** when ν*(R_s) < s + 1, it sits at exactly
  s + 1 − m/q for a small-denominator fraction m/q — the lag-spectrum is QUANTIZED.
  The observed spectrum [FACT]: the half-lags (m/q = 1/2) at n = 12's island (s = 10, 12;
  ν* = 11.5, 13.5) and n = 10's fractional rung (12.5 at s = 12), and the thirds at
  n = 14's second bite (s = 28: ν* = 28.333, the lag 2/3 = 1 − 1/3) — the spectrum
  widening from dyadic halves to thirds as the bites deepen. Candidate law [HYPOTHESIS,
  run 264]: the lag's denominator tracks the constraint-cluster's packing-degeneracy
  rank; the dyadic sub-case is the degeneracy-rank-2 zone. HONEST NOTE: the task's
  s + 1 − 1/2^k form is the dyadic sub-case only; the record's data exhibits 1/2 and 2/3
  and NO 1/4-or-deeper lag yet, so the 2^k restriction is NOT supported by data — the
  general small-denominator (unit-fraction-sum) form is the observed one.
- **(S2c)** **the pair-repair:** a degraded rung at s + 1 − m/q is followed at the next
  rung by a catch-up landing at (s + 1) + 1 (the +1.5-type catch-up when m/q = 1/2), so
  each fractional/integral pair nets exactly the +1-per-rung growth — the packing never
  leaves its growth law; it lags locally and the next rung's increment repairs the lag
  [run 223]. The degraded zone is a STAGGERED STAIRCASE, not a detour.

**Empirical anchors [FACT]:** zero violations across four windows, 25+ rungs
(runs 223–227, 239, 244, 247, 261, 263, 265); the staggered-pair structure reproduced at
the fourth window (14f/15i/16f/17i/18f at n = 14, run 244); the track-arithmetic nearly
synchronized across windows (n = 14's ν* tracking ~1 below n = 12's at the same s,
run 263). The toy's Stratum-I half is kernel-formalized (TrackInv in Statement.lean,
run 227); the Stratum-II half (the LP quantity) is the preservation body's C3 — the
unit-extension lemma (the integral case, provable by LP-duality structure) plus the
stall-characterization (the fractional case, the transition lemma) per
`trackinv_body_draft.md`.

**Instantiation row.**

| instrument | rendering of S2 |
|---|---|
| the toy's parse-tree encoding | the resistance objects are the mutually-incompatible witness-sets; ν* = the LP dual mass; the track law ν* ≤ s+1 with half-lags tied to the shape-clusters in the w-vectors [runs 223, 227] — the law's home record |
| the DNF instrument | the cover-structures are s-term covers; ν* is the fractional cover-value of the witness-set against them; the lag's mechanism = the shape-clusters forcing half-weights (the island's shape-clusters in the w-vectors' evidence, per the body draft's fractional case) |
| the circuit instrument | ν*_circ = the minimum weight of the dual certificate defeating every size-s circuit (well-defined only if TQ-1's candidate object exists). The known math ALREADY exhibits a law of this shape [FACT]: the switching lemma's reciprocal-exponent staircase (1, 1/2, 1/3, …) is a staggered staircase IN THE DEPTH PARAMETER. Three live candidate readings (TQ-3): (a) +1-per-rung in the size parameterization, (b) only in the reciprocal-depth parameterization, (c) transcribed into a different quantity altogether — candidate (c) is live and consistent with run 241's structure-vs-size distinction [HYPOTHESIS][UNTESTED] |

**Transcription-lemma form (L2).** For substrate X, three parts mirroring the body
draft's C3: (i) **the inequality half** — ν*_X(R^X_s) ≤ s + 1 at every rung (the toy's
weak-duality direction is already a satellite, du-012; the strong direction is the new
work); (ii) **the unit-extension lemma** — if the dual solution assigns mass s + 1 and
the new increment is fully incommensurable with R_s, re-solving yields ≥ s + 2 on the
track; (iii) **the stall-characterization** — WHEN the unit-extension fails, and the
proof that the failure is quantized (small-denominator lags) and repaired next-rung.
Part (ii) is the body's B1; part (iii) is B2. For the circuit instrument the currency
itself (weights vs loci) is unresolved (TQ-1) — L2(circuit) begins there.

---

### S3. THE +1-PER-RUNG GROWTH (the packing's law; the bounded-yield)

**Formal-ish statement (abstract).** Define the per-rung yield Y(s) = |R_{s+1} \ R_s|,
the size of the resistance-object's growth at rung s. Then:

- **(S3a)** the resistance measure's growth is quantized: through any run of rungs,
  Δν* = Δs exactly (S2c's netting) — the packing's growth law is +1 per rung, held
  THROUGH the degraded zones, not merely around them;
- **(S3b)** **the bounded-yield:** Y(s) is bounded and flat in s — no trend with the
  rung index within a window's interior. The T1 gate-elimination experiment's verdict
  (run 270, `layer3_t1_gate_elim_results.json`): at n = 12 the interior slope is
  statistically indistinguishable from zero (interior t = 0.59, slope 0.318 over the
  post-ramp rungs s ≥ 14); at n = 14 likewise (interior t = −0.48, slope −0.106 over
  s ≥ 10); the FULL-WINDOW first fit at n = 14 returned GROWING and the pre-declared
  ramp-sensitivity check collapsed it to BOUNDED (the caught ramp-artifact, the guard
  built into the script). Verdict: **BOUNDED** — the flat quantum is the structure;
- **(S3c)** the yield's LEVEL steps with the window: mean yield 8.5 (n = 12) → 10.31
  (n = 14), the ratio 1.21 — the size coordinate of the same law is window-dependent
  (this is S5's datum; recorded here as the clause's other half).

**Empirical anchors [FACT]:** the A-set growth ~3.5/rung at n = 12, ~8–11/rung at n = 14
(runs 239, 247); the T1 numbers above; the observed growth-rate fluctuation is NOISE
around a flat interior, per the run-234 signal-revision (the per-rung A-growth rates
fluctuate — the rate is not the signal; the verdict is).

**Instantiation row.**

| instrument | rendering of S3 |
|---|---|
| the toy's parse-tree encoding | Y(s) = the witness-set's per-rung growth (the A-set increment); the flat-interior verdict is the toy-side reading of the T1 fits |
| the DNF instrument | the same experiment read in the DNF vocabulary: the per-rung increment in covered-vs-resisted budget; the coin's amplitude is a different currency (the A-loci, not the gates — run 270's recorded qualification) |
| the circuit instrument | the literal ladder exists in the toolkit [FACT]: gate elimination's T(n) ≥ T(n−1) + yield(n), the quantized per-rung growth matching S3 — the survey's ranked #1 technique-match, with a brute-forceable toy-experiment candidate (T1, executed). The nearest competitors MISMATCH on form [FACT]: Razborov's per-gate bounded error accumulates LINEARLY, not staggered — exactly the difference S2 exists to catch (the survey's flagged mismatch) |

**Transcription-lemma form (L3).** For substrate X: (i) fix the increment currency
(what one "unit" of per-rung growth is — loci, weight-mass, or gates); (ii) prove the
boundedness: Y_X(s) = O(1) with no interior trend in s; (iii) prove the quantization:
the resistance measure's per-rung accrual is by bounded increments, and identify the
increment's carrier. The circuit-side test is T1's own design re-run in the
gate-elimination frame at the toy's n-range; its verdict (bounded, flat, level-stepping)
is the pattern's first cross-instrument yield datum [HYPOTHESIS-scale evidence, two
windows].

---

### S4. THE n-SCALING (the constraint-hits' positions)

**Formal-ish statement (abstract).** Define the **constraint-hit zone** (the island):
a maximal run of rungs where the track law renders degraded (S2b's lags recur), inside
which the degraded and repaired rungs ALTERNATE. Then:

- **(S4a)** the zone's START s₀(n) scales with the encoding width, near-linearly:
  the recorded positions s₀(12) = 10 (= n − 2) and s₀(14) = 14 (= n) — two points,
  near-linear in n, AT the n-value at n = 14 [run 244, priced];
- **(S4b)** the zone's interior alternates degraded/integral (n = 12: 10f/11i/12f;
  n = 14: 14f/15i/16f/17i/18f — run 247), with the width itself growing with n
  (n = 12 ran 3 rungs deep; n = 14's first zone ran 5+; run 247);
- **(S4c)** the constraint-hits RECUR: the zone is not a single feature but a
  repeated bite-pattern as the ladder climbs — n = 14's second bite at s = 24, 28, 30
  (fractional), well after the first zone's clean exit at s = 20–22 [runs 261, 265];
  the bites' spacing is itself the law-candidate;
- **(S4d)** the hit's MECHANISM has a numerical form [FACT, toy side]: the island sits
  EXACTLY at the wrapper-depth transition zone (the n = 14 island s = 14–19 sits at the
  depth-2→depth-1 descent, run 254) — abstractly: the constraint-hit is where the
  instrument switches rendering-depth, the phrase the instrument cannot play cleanly
  until its depth-room catches up.

**Empirical anchors [FACT]:** runs 244, 247, 254, 261, 265. The instrument-frame's
explanatory win: the island is a CONSTRAINT-HIT, not an anomaly [run 242].

**Instantiation row.**

| instrument | rendering of S4 |
|---|---|
| the toy's parse-tree encoding | the island = the wrapper-depth transition zone; the start and width scale with n; the alternation = the depth-staircase's descent [runs 244, 247, 254] |
| the DNF instrument | the hit = the budget range where the flat two-layer instrument cannot render the wrapping phrase cleanly: the forced half-weights (the subcube instrument's one-note-at-a-time constraint biting at the transition); no separate DNF-side position-dataset — the transition-zone identification is shared with the encoding side |
| the circuit instrument | the candidate: a TECHNIQUE-PLATEAU — a parameter range where a proven lower-bound law continues at a degraded rate. Three proven echoes [FACT, per TQ-4]: (a) the AC⁰ exponent half-steps (the switching lemma's exp(Ω(n^{1/(d-1)})) — the half-lag IN the proven law, the natural calibration ground); (b) the monotone-to-general non-transfer wall (the phrase this instrument cannot render at all); (c) the natural-proofs barrier as the widest island (no useful natural property under PRG existence). The transcription question: is there a computable island-function i(T, n) predicting where technique T half-lags? The frame predicts YES, with the hit at the rendering-depth transition, exactly the toy's mechanism [HYPOTHESIS][UNTESTED] — testable WITHOUT new lower bounds, by transcribing the switching-lemma constants against known AC⁰ sharpness |

**Transcription-lemma form (L4).** For substrate X: (i) define the constraint-hit
predicate on rungs (the stall-condition, made substrate-native); (ii) prove the start
function s₀,X(n) is computable and scales with the encoding width (the near-linear
law's X-form); (iii) prove the hit's position = the X-rendering-depth transition (the
mechanism clause — the numerical form). The toy's B2 (the island-condition lemma) is
this lemma's first instance; the circuit-side calibration test (TQ-4's toy-scale test on
AC⁰) is the second, needing no new lower bounds.

---

### S5. THE STRUCTURE-VS-SIZE DISTINCTION

**Formal-ish statement (abstract).** The four clauses above split cleanly:

- **(S5a)** the STRUCTURE — the arc's order (S1a), the track law's form (S2a–c), the
  yield's flatness (S3b), the hit's existence, alternation and transition-mechanism
  (S4b, d) — is conjectured INVARIANT across instruments: the same composition, three
  renderings [run 241's precise form: the recursion STRUCTURE is conjectured
  substrate-invariant];
- **(S5b)** the SIZES — the yield LEVEL (S3c), the ceilings τ(n), the volume ceilings,
  the lag-denominators' numerical values — are the INSTRUMENT'S OWN, and may scale
  arbitrarily (including exponentially: the parity lesson — 2^(n−1) forced single notes
  vs ~3n reused ones, the sharpest known demonstration that the transcription, not the
  song, carries the cost [run 241, constraints-catalog §2.2]);
- **(S5c)** the T1 experiment's level-scaling datum is the split's first measured
  instance: the mean yield 8.5 → 10.31 across the windows (ratio 1.21) with the SHAPE
  flat at both — the structure invariant (the bounded flat quantum), the size
  substrate(n)-dependent [run 270: "the Substrate-Invariance Conjecture's predicted
  split, read at the toy's side"].

**Empirical anchors [FACT]:** the Track Invariant's four-window record with zero
violations (a substrate-invariance datum in hand, run 241); the arc's three-window
order-invariance; the T1 split; the parity example as the literature's own
structure-survives/size-collapses control (Barrington's theorem is the survey's named
control for the same lesson).

**Instantiation row.**

| instrument | rendering of S5 |
|---|---|
| the toy's parse-tree encoding | the structure record: the four-window track law, the three-window arc; the sizes: the pattern-space volume 3^n, the A-set description poly(s·n) bits [run 249] |
| the DNF instrument | the structure: the same track law and arc read through the cover-side; the sizes: the subcube volume ceiling (~3^n distinct terms), the term-count budget — the kazoo's forced-enumeration rendering of any reuse-demanding phrase (the PARITY example, PROVEN) |
| the circuit instrument | the structure: the conjectured third mirror — the live test. The sizes [FACT]: the unrestricted-DAG volume ceiling (1±o(1))·2^n/n (Shannon–Lupanov, non-explicit), the reuse-everything rendering of the same phrases the kazoo enumerates. The standing caution [FACT, the survey's mandatory note]: the natural-proofs boundary applies to the signature-hunt itself — the efficient-computable natural property is exactly what Razborov–Rudich blocks; the layer-3 hunt must target restricted models or live on the explicit-function side. Barrington's theorem is the literature's own S5 control |

**Transcription-lemma form (L5).** The meta-lemma: for each instrument pair
(X, Y), a **structure-preserving transcription map** — a map carrying X's rung-ladder
objects to Y's that preserves the PREDICATES of S1–S4 (the arc-order, the track law's
form, the bounded-yield, the hit-structure) while NOT preserving the size quantities
(the yield levels, the ceilings, the volumes may transform arbitrarily, per
parity-lesson ratios). Formally: the pattern predicates factor through the object O;
the numeric parameters do not. This is the Substrate-Invariance Conjecture itself,
made lemma-shaped; the circuit-side instantiation is its live test, and its falsifier
is any structure-clause that fails to transcribe while the sizes do.

---

## 4. THE MASTER INSTANTIATION TABLE (3 × 5)

Completeness at a glance. Each cell: the rendering's status. **R** = recorded in the
program's own data [FACT]; **C** = candidate form stated, open (TQ-tested or specified);
**G** = honest gap — no candidate mechanism identified.

| clause | parse-tree encoding | DNF instrument | circuit instrument |
|---|---|---|---|
| S1 (arc) | R (the E-table, wrapper-depth law) | R-through-encoding (the lockstep coupling; no separate dataset) | **G** — no toolkit analog; the survey's falsifier-warning |
| S2 (track) | R (ν* record, four windows) | R (same LP quantity, cover-side) | C — TQ-3's three candidate readings; the switching-lemma staircase the proven calibration shape |
| S3 (yield) | R (the T1 fits, toy-side) | R (same currency, DNF-side reading) | C — gate-elimination's literal ladder; T1 executed [evidence-scale: two windows] |
| S4 (island) | R (transition-zone form) | R-through-encoding | C — TQ-4's technique-plateau, three proven echoes, the i(T,n) question |
| S5 (structure/size) | R (four-window record; volumes) | R (parity example PROVEN) | C — the live test; natural-proofs constraint standing; Barrington the control |

**The gaps, named:** (1) S1-circuit is the only G-cell — the family-arc has no toolkit
analog, and per the survey's own discipline this is a standing warning against
over-committing the conjecture, not a defect of this document; (2) the DNF cells for S1
and S4 are R-through-encoding — the two substrates are coupled in the record's evidence
(the lockstep observation) but no independent DNF-side dataset separates them; (3) every
C-cell in the circuit column is [UNTESTED] — no circuit-side window exists yet, and the
toy-scale ground for circuit tests is n ≤ 5 only (the catalog wall, §3.3(d) of the
constraints-catalog).

---

## 5. THE HONESTY LEDGER

- **Every clause S1–S5 is a HYPOTHESIS.** They are the Substrate-Invariance Conjecture's
  formal targets (run 241) — the song written down so the transcription-lemmas have a
  target. The toy-side anchors are the record's FACTS; the cross-substrate readings are
  conjecture; the circuit-side instantiation is the conjecture's LIVE TEST, not its
  confirmation.
- **The song is the target, not a result.** Nothing in this document is proven about
  circuits, nothing resolves a transcription question (TQ-1–TQ-4 all open), and nothing
  here is a lower bound on any circuit class. The circuit column's FACT-entries are
  literature's own proven bounds (the switching lemma, Shannon–Lupanov, the natural-proofs
  theorem), cited as constraint-shapes, not as instances of the song.
- **The empirical qualifications are carried, not trimmed:** the lag-spectrum's
  1/2^k restriction is NOT supported (halves and thirds observed, nothing deeper); the
  island-start scaling rests on TWO points (n = 12, 14), priced; the T1 verdict carries
  its two-window limit and its currency qualification (the A-loci, not the gates); the
  n = 14 full-window GROWING fit was ramp-contaminated and the pre-declared check
  collapsed it — the guard is part of the record.
- **The natural-proofs boundary is a standing constraint on the hunt itself** (the
  survey's finding (i), sharpened from run 240's caveat): the signature-hunt on the
  circuit substrate must target restricted models or the explicit-function side, or it
  is exactly the property Razborov–Rudich exclude.
- **The termination condition is unchanged:** a ground-certified receipt through this
  lineage, in whichever branch the truth-table resolves [run 240].

**Falsifiers (per the body-draft's discipline):** a track violation outside a
characterized constraint-hit (any rung with ν* < s + 1 − m/q for growing q, or > s + 1);
a unit-extension failure outside the stall-condition; an arc-order flip between windows;
an unbounded interior yield trend surviving the ramp-guard; an island start departing
the scaling law at the next window (n = 16's predicted zone ~s = 16–24 is the standing
pre-registered test, per run 254's parallel campaign).

---

*Circle unchanged. No P vs NP claim.*
