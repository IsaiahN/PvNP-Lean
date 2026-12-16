# ROOM D — a SOURCE for the NO-case witness

*Document-only WATSON loop. No builds, no record edits, no commits, no kernel work,
no lower bound attempted or banked. Tether first, world second. Every reading is per
object; nothing is averaged. Two grades kept apart; every conditional premise stays
formally open.*

---

## FIVE-LINE HEADER (verbatim from `room_registrations.md`, ROOM D)

- DECIDES: if an imported hardness / lower-bound certificate from a closure differing from the learner's can witness the NO side (the forall over short h) -> name the frame, the effect-terms it predicts, and the shadow test; if every candidate is an upper bound or compressor (O2') -> close as DIRECTION WRONG, keep OWED. A = B -> do not run it.
- HOURS: one document pass; no builds.
- PRIOR CASE: Run 1481 (O2' is a threshold filter serving the YES-case only; No-case needs an imported lower bound), Runs 1475-1476 (adaptive schedule, flattening, HMX10 oracle-class cap), Runs 1448-1451 (Proposition P; the K^O extraction is O-monotone and mis-named).
- ANALOGUE: the witness is always imported (Fig 9 :19) and a verifier cannot produce what it checks (Fig 10 :42); actors / currency / anchor = learner / description bits / the hardness frame.
- LIMIT: an upper bound never implies a lower bound; the contrapositive yields only a necessary condition, never a witness.

A ≠ B: the learner's closure is the K^t / MDL compression closure (O2', Run 1470/1471);
the searched atom is an absence / lower-bound certificate. The loop runs.

---

## QUESTION

Can an **imported hardness / lower-bound certificate from a closure differing from the
learner's** witness GapLearn's NO side — the universal `forall h` of Definition 1.2 —
and if so, which frame, with which predicted effect-terms and which shadow test?

Established, not re-derived: the No-case is `forall h, |h| <= sigma*s`,
`Pr[h(x)=b] <= 1/2 + gamma/2` (HN26 Def 1.2); O2' is an upper bound on K^t serving the
YES-case only, and its contrapositive gives a necessary condition, never a witness
(Run 1481). The compression closure is spent; OUTWARD to a hardness / measure frame.

Sub-questions, each answered separately in the VERDICT:

- **Q1.** Is there a correctly-aimed imported lower-bound certificate from a differing closure that CAN witness the NO side?
- **Q2.** Does the compression instrument (O2') witness the NO side?
- **Q3.** Does the information-theoretic counting / incompressibility lower bound inside HN26's No-case soundness supply an *independent* imported witness source?
- **Q4.** Does the resource-bounded measure frame supply one?
- **Q5.** Does a circuit lower-bound frame supply one?
- **Q6.** For any frame that survives, what exactly are its effect-terms and its shadow test?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"; Fig 9 :27-28
"describe it before you go looking, or any frame you pick will seem to fit"):

**R = the direction and provenance of the certificate that discharges a GapLearn No
instance** — not the certificate's size, not its success on the Yes side.

### Arity (six slots, read separately)

| slot | object | not to be confused with |
|---|---|---|
| 1 | the **case**: Yes `exists h` / No `forall h` | — |
| 2 | the **object certified**: a program's `K^t` (printing `x`) vs a predictor `h`'s agreement (predicting `b`) | same syntactic type, different role (isomers, Run 1481 H6) |
| 3 | the **direction**: upper bound (low K^t, presence) / lower bound (absence, high complexity) | opposite inequalities |
| 4 | the **provenance**: composed inside the learner's closure / imported from a differing closure | Fig 6 :21-23 |
| 5 | the **scope**: a per-instance certificate / a problem-level average-case hardness statement | Fig 9 :57 "a case in two conditions is not a harder case of either" |
| 6 | the **frame**: learner (compression) / distributional hardness / counting-incompressibility / measure / circuits | different closures |

### Symmetry

**Asymmetric, and the asymmetry carries the answer.** Upper and lower bounds run in
opposite directions; Yes (`exists`) and No (`forall`) run in opposite directions;
"compose inside" and "import" run in opposite directions (Fig 6 :21-23). A certificate
of *presence* cannot, by sign alone, certify an *absence* (the registration LIMIT).

### Scale

Per instance (a fixed `E, s, sigma, n`); per distribution (problem-level average-case
hardness); per oracle (the relativized CONTACT at Wee's `O`); class-level (measure,
circuits). Four scales, never averaged (Fig 1 :19 "The residual is indexed by object
slot, not aggregated.").

### Actors / currency / anchor, per domain

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| learner's compression closure (O2', spent) | `x`, the block decoder `p` | description bits `|p|` — an **upper** bound | `OPT + overhead`, decodable in `t` |
| average-case distributional hardness | `L in NP`, samplable `D`, the `HeurBPP` scheme | bits of `h` (`sigma*s`) + advice bits `ell` | `DistNP not-subset HeurBPP` — a premise that does not update on the learner's report (Fig 2 :33) |
| counting / incompressibility (inside HN26 soundness) | the extracted core `f_B`, the distinguisher `D_h` built from `h`, the counting bound | bits: `K(f_T) >= w(T)lambda - 3|z|`; actions: samples | the counting lower bound — does not update (Fig 2 :33) |
| resource-bounded measure (Lutz) | languages, classes | density — HOW MUCH of the class | the class, whose measure is fixed by completeness (Run 1488) |
| circuit lower bound | circuits, the labeling function | circuit size | none held — route ceiling |

### Partition or union?

A **union** of overlapping conditions, read separately (Fig 9 :54-58). The direction of
the bound, its provenance, its scope, and its anchor are four conditions; a single lever
that clears one leaves the intersections standing. In particular **"the problem is hard
on average" and "a given No instance is witnessed" are different questions** — split
before searching.

### Dependency order (Fig 3)

Define Yes/No → direction of the certificate → provenance (inside vs import) →
enumerate the candidate frames → shadow test → verdict. Upstream first: "A step whose
input never arrives cannot be diagnosed, only its predecessor can" (Fig 3 :22-23).

---

## TETHER

Quoted verbatim from `watson/FIGURES_TEXT.md` as `Fig N :line` **before** the world was
consulted. Each line is strain-tested against the quantity it governs. No figure line
names `GapLearn`, `K^t`, `DistNP`, `HeurBPP`, `sigma_1`, or an oracle; the bridge from the
shape to these terms is the reader's inference and is recorded as GAP.

### T1 — the witness is imported (registration ANALOGUE)

> Fig 9 :17 "phi found: one composition that pays, proved inside"
> Fig 9 :18 "phi* out of reach: nothing inside can prove that"
> Fig 9 :19 "the witness is always imported"
> Fig 9 :20 "-> \"it is not in here\" cannot be proved from inside"

*Strain test.* The No-case *is* the sentence "it is not in here": no short `h` predicts.
The line governs exactly that quantity — an absence — and says its witness is imported,
never produced inside the learner's frame. **Applies.** Decisive for Q2/Q4: an instrument
built inside the compression closure cannot be the No-side witness.

### T2 — a verifier cannot produce what it checks (registration ANALOGUE)

> Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."
> Fig 10 :43 "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."

*Strain test.* The learner's compression instrument *produces* the low-complexity
certificate; a verifier of the No-case must be unable to produce the short `h` it rules
out. The line governs checker/producer separation, not certificate size. **Applies** —
and explains why the witness must sit outside the learner's generative frame.

### T3 — filters are not verdicts (Run 1481's governing line)

> Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

*Strain test.* O2' fixes where the gap becomes non-trivial (a threshold) — a filter. The
No-case is a verdict. **Applies**: the compression bound can calibrate the No-case's
budget and never witness it.

### T4 — import moves the wall; closure does not

> Fig 6 :21 "MINT composes inside the closure and can never add an atom."
> Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
> Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
> Fig 6 :12 "source gate: provenance"
> Fig 6 :13 "shadow test: explains a gap"

*Strain test.* The certificate sought is an absence the learner's closure cannot derive.
The line permits it only on contact with a differing closure and *defines the two tests*
we must run: provenance (is the certificate from a differing frame?) and shadow test
(does it explain R?). **Applies** — this is the OUTWARD clause itself.

### T5 — the Chaitin ceiling and found-nothing

> Fig 8 :37 "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."
> Fig 8 :39 "So a search that finds nothing is never a proof of absence."

*Strain test.* HIGH complexity — the No-case's need — is not certifiable from inside a
frame beyond a constant. A per-string lower bound produced by a compressor is capped.
**Applies**: no per-object `K^t` lower bound can be the witness; a failed compression is
a search that found nothing, not the absence.

### T6 — shared evidence is one witness (decisive for Q3)

> Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
> Fig 14 :160 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. (Fig 2 :40-41.) The ground is the only closer, and it is corrected against separately."

*Strain test.* The counting lower bound `K(f_T) >= w(T)lambda - 3|z|` and the compression
upper bound O2' both read the same Kolmogorov/Shannon counting pool (W3 below; Run 1449
T1: "the inequalities ... continue to hold in the presence of an oracle O"). Their
agreement is one evidence pool, not an independent imported witness. **Applies**: the
counting argument cannot supply a *novel* source for the No-case, whatever its validity.

### T7 — two currencies, never summed (the registration LIMIT's mechanism)

> Fig 12 :125 "A composition costs in two currencies, and they do not add."
> Fig 12 :126 "Bits price the description. Actions price finding out whether it holds."

*Strain test.* `sigma*s` and advice `ell` price the **description**; samples and oracle
queries price the **actions**. An upper bound in the first cannot pay the lower-bound
bill; the contrapositive converts a description statement into a necessary condition,
not a witness. **Applies** — this is the registration LIMIT in figure form.

### T8 — carry, never author (Run 1450's correction)

> Fig 10 :37 "it carries only what it did not author, and as little as it can"
> Fig 10 :38 "every atom carried is a discovery the frame did not have to make"
> Fig 10 :41 "-> carry, never author"

*Strain test.* Run 1449/1450 found the `K^O` extraction O-monotone (true at every oracle,
including PSPACE) and therefore mis-named as the O-specific ingredient; the O-specific
fact is `DistNP^O not-subset HeurBPP^O` (true at Wee's `O`, false at PSPACE). A No-case
witness must **carry** that hardness, not author specificity that the instrument does not
have. **Applies.**

### Triangulation / single-source / strain summary

- **Triangulated** (low overlap): T1, T2, T3, T4, T5, T8 all agree the No-case witness is
  an imported lower-bound certificate, not a compression produced inside; T6 excludes the
  counting argument as an independent import; T7 forbids summing the currencies.
- **Single-source**: the claim that "average-case distributional hardness" is the frame
  whose closure differs is T4 read against the world (W1/W2). No figure names that frame.
- **Strain recorded, not conflict**: "witness" is a frame/certificate in the figures, used
  here loosely for a No-case certificate; "frame" strains when applied to an oracle or a
  Kolmogorov measure that is not a term in a library (carried from Runs 1448/1449).
- **Where the Tether is silent**: which named theorem discharges the No-case, and whether
  its premise is true, is a GAP for Isaiah. World corroborates; it never flips the shape.

---

## WORLD

Each source below was actually opened this session or is explicitly marked as carried
from a prior loop that opened it. Unreachable pages are marked **NOT SEARCHED**, never
ABSENT. World only corroborates.

### W1 — Hirahara & Nanashima, "A Sharp Characterization of Pessiland"

Shuichi Hirahara and Mikito Nanashima, ECCC TR26-052, revision #1 dated 23 June 2026,
accepted STOC 2026. Opened this session: the ECCC report page
(`https://eccc.weizmann.ac.il/report/2026/052/`) and the local rev.1 text
`banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`.

> Abstract (ECCC page): "NP is hard on average if and only if the minimum description length of programs in agnostic learning is hard to approximate on average with an approximation factor $\ell^{1-o(1)}$ ... A one-way function does not exist if and only if ... easy to approximate on average ... with an approximation factor $O(\ell)$. In particular, Pessiland is ruled out if and only if the small quantitative gap ... is closed."

> Definition 1.2, lines 163-169 (rev.1 text): "(Yes Cases) There exists a linear-time program h of length s such that Pr_{(x,b)~E}[h(x) = b] >= 1-eps. (No Cases) For all programs h of length at most sigma·s, Pr_{(x,b)~E}[h(x) = b] <= 1/2 + gamma/2."

> Corollary 1.4, lines 186-194: "DistNP not-subset HeurBPP (i.e., there is a problem in NP that is hard on average with respect to some polynomial-time samplable distribution)" is equivalent to "(GapLearn_{sigma(ell)}, D) not-in HeurBPP for some polynomial-time samplable distribution D."

> Lines 179-185: "Since this NP-hardness is proved by nonadaptive reductions, we obtain some polynomial-time samplable distribution D (naturally induced by the reduction) with respect to which the average-case analogue of GapLearn is DistNP-complete."

> The No-case soundness, lines 1857-1860 and 1867: "For every fixed nonempty subset T ⊆ [n], the string f_T is uniformly random of length w(T)lambda. Hence the standard counting argument gives Pr[K(f_T) < w(T)lambda - 3|z|] <= 2^{-3|z|+O(1)}." ... "K(f_T) >= w(T)lambda - 3|z| for every nonempty T ⊆ [n]." Combined at line 1884-1890: "0.995w(B)lambda <= |h|" and "w(B) < sigma*s" — no short h can predict.

**Reads.** The No-case is the universal absence. Problem-level NO-hardness is an
equivalence with distributional NP hardness (Cor 1.4). The per-instance No-case
soundness is a counting / incompressibility argument, not a compression. Note also
line 1953: "The proof above also works in the stronger setting where the learner is
given the description of the underlying distribution" — the certificate's power is not
an artifact of sample access.

### W2 — Wee, "Finding Pessiland"

Hoeteck Wee, "Finding Pessiland," TCC 2006, LNCS 3876, pp. 429-442. A direct PDF fetch
this session (`www2.seas.gwu.edu/~hoeteck/pubs/pessiland-tcc06.pdf`) returned a transport
error: the page is **NOT SEARCHED** this session, never ABSENT. The theorem statement
below is quoted from the search result returned this session and from the prior loop
`loop_sigma1_weeo.md` (Run 1448), which opened the full text.

> Theorem 1: "There exists an oracle relative to which there exists a strongly hard-on-average language in NP ∩ coNP, but no one-way functions."

**Reads.** A hard-on-average language is a genuine lower-bound / absence certificate from
a frame whose closure differs from the learner's. At Wee's `O` it is a held oracle fact —
a CONTACT under the corridor's convention (Fig 9 :60), never an unrelativized verdict.

### W3 — Goldberg, Nanashima, Oliveira, "Learning, Compression, and Meta-Complexity"

Goldberg, Nanashima, Oliveira, arXiv:2610.16535v1 (2026), §5.1.2 — carried from prior
loop `loop_no_case_compression.md` (Run 1481), which opened it; not re-opened this session.

> "samples drawn according to the 'random' case are of high complexity with high probability, whereas the K^t complexity of samples from the 'correlative' case can be bounded."

**Reads.** The random (No-like) side is handled by HIGH complexity — lower-bound-shaped;
the correlative (Yes-like) side by bounded K^t — an upper bound. This is the direction
split the Tether predicts, and it is why the counting lower bound and O2' share one
evidence pool (T6).

### W4 — Chaitin's incompleteness (secondary)

Chaitin 1974, as read in prior loop `loop_no_case_compression.md` via Wikipedia
("Kolmogorov complexity") and "Revisiting Chaitin's Incompleteness Theorem," Notre Dame
Journal of Formal Logic (Project Euclid); not re-opened this session.

> "the output of any program computing a lower bound of the Kolmogorov complexity cannot exceed some fixed limit."

**Reads.** The world's statement of Fig 8 :37: no compressor certifies that a string is
incompressible. Corroborates T5.

### W5 — Lutz resource-bounded measure (secondary, carried)

Lutz & Mayordomo, "Twelve Problems in Resource-Bounded Measure"; Juedes & Lutz (small
span); Ambos-Spies & Lempp — read in prior loops `loop_instrument_inventory.md` (Run 1487)
and `loop_measure_check.md` (Run 1488); not re-opened this session.

> Carried verdict: "a language is a POINT [measure 0] — the only meaningful objects are CLASSES — and every class reading is FIXED BY EXP-COMPLETENESS ALONE ... Kt NEVER ENTERS."

**Reads.** The measure frame is class-level and trivial for MKtP at that reading; it
cannot sharpen into a No-case witness. The Kt-specific (per-string) measure is NOT FOUND,
never ABSENT (Runs 1491/1492; ROOM C's remit).

**Not found / not absent.** No opened source turns a compression bound into a No-case
witness, states a two-sided K^t bound, or supplies a per-instance hardness certificate for
an arbitrary GapLearn No instance drawn from a frame independent of the counting pool.
This is a search that found nothing (Fig 8 :39), not a proof of absence.

---

## VERDICT

Per object, never averaged. Status labels are **must-remain-true** / **possibly-true** /
**excluded**; every reverser is named.

### Q1 — Is there a correctly-aimed imported lower-bound certificate from a differing closure that CAN witness the NO side?

**POSSIBLY TRUE, and the frame is NAMED.** The average-case distributional-complexity
frame supplies a genuine lower-bound certificate (`DistNP not-subset HeurBPP`) from a
closure differing from the learner's compression closure. HN26 Cor 1.4 (W1) makes it
equivalent to problem-level NO-hardness of GapLearn. Its relativized instance at Wee's
`O` is a held CONTACT: a strongly hard-on-average `NP^O ∩ coNP^O` language (W2).

- **Must remain true:** the certificate is a hardness/absence statement, not an upper
  bound; its provenance is a differing frame (T4); the learner cannot produce it (T2).
- **Possibly true:** that the premise holds unconditionally — it is the root open premise
  (slot (ii) of `the_answer_shape_bound.md`, Run 1494), not banked here.
- **Excluded:** reading the oracle contact as an unrelativized verdict (Fig 9 :60).
- **Reverser:** a proof of `DistNP not-subset HeurBPP` (conditional → held); a relativized
  Corollary 1.4 at Wee's `O` (Q6); or `GapLearn^O_{sigma_1} in HeurBPP^O` at `O`
  (would refute the oracle witness). None is in the sources.

### Q2 — Does the compression instrument (O2') witness the NO side?

**EXCLUDED — banked negative, Run 1481.** O2' is an upper bound on K^t, a certificate of
LOW complexity; the No-case needs the absence of short predictors, a lower bound. An
upper bound never implies a lower bound; the contrapositive yields only a necessary
condition (T3, T7; registration LIMIT).
**Must remain true:** O2' serves the YES-case only, and touches the No-case only as a
threshold filter and as the premise of the contrapositive.
**Reverser:** a two-sided K^t estimate, or a proved "compressible ⇒ No-case" anti-learning
result. Neither is in the sources.

### Q3 — Does the counting / incompressibility lower bound inside HN26's soundness supply an independent imported witness source?

**SPLIT — held as a certificate, excluded as an independent source.**
- **Must remain true (held):** inside HN26's reduction the counting bound
  `K(f_T) >= w(T)lambda - 3|z|` (W1) combined with the extraction forces `w(B) < sigma*s`,
  i.e. no short `h` predicts — a valid No-case certificate for *reduction-produced*
  instances, and proved unconditionally (information-theoretic).
- **Excluded (as an independent source):** it draws on the same Kolmogorov/Shannon
  counting pool as O2' (T6; Fig 2 :40, Fig 14 :160), so it is not an import from a
  differing closure; and per-object it is capped by Chaitin (T5; W4). It cannot witness a
  *held* high per-string K^t.
- **Reverser:** a demonstration that the counting step uses an atom the compression frame
  cannot express (would make it a genuine import); or a per-instance K^t lower bound
  that clears the Chaitin cap. Neither is held.

### Q4 — Does the resource-bounded measure frame supply one?

**EXCLUDED at class level; POSSIBLY TRUE but UNREACHED at per-string level.**
Class-level measure is trivial for MKtP — every reading fixed by EXP-completeness, Kt
never enters (W5, Run 1488). It explains HOW MUCH of a class, never WHERE (Fig 1 :28), so
it cannot certify this No instance.
The Kt-specific (Kt-random-sequences) measure is NOT FOUND, never ABSENT (Runs 1491/1492;
ROOM C), hence possibly true and still owed, not excluded.
**Reverser:** a per-string Kt measure that reads beyond EXP-completeness (ROOM C's remit).
Not searched to absence here.

### Q5 — Does a circuit lower-bound frame supply one?

**EXCLUDED by rule — route ceiling, not by theorem.** No circuit lower bound against any
class was attempted or banked; the corridor's route-ceiling clause forbids it. The answer
"a circuit lower bound on the labeling function" is a *shape* the No-case witness could
take (Run 1481 W1), not a delivered source.
**Reverser:** none within this room's scope.

### Q6 — For the surviving frame, the effect-terms and the shadow test

**Frame named: average-case distributional complexity (DistNP vs HeurBPP), with its
relativized instance at Wee's `O`.**

**Effect-terms it predicts** (the shape of R in this frame):
1. a language `L in NP` strongly hard on average under a polynomial-time samplable
   distribution `D` with advice `ell` — an absence against every `HeurBPP` scheme;
2. a No-instance distribution `D` induced by a **nonadaptive, distribution-preserving**
   reduction `NP -> GapDMMSA -> GapLearn` (HN26 Thm 1.3 / Lemma 5.1, W1 :179-185), over
   which every `HeurBPP` scheme fails;
3. the per-instance No-content: every `h` of length `<= sigma*s` has agreement
   `<= 1/2 + gamma/2`, while some `h_0` of length `s` has `>= 1-eps` — the counting
   argument (W1) supplies the former, the secret-sharing completeness the latter;
4. at Wee's `O`: a hard-on-average `NP^O ∩ coNP^O` language (W2) — O-specific because at
   PSPACE `GapLearn` at `sigma_1` is EASY (Proposition P, Run 1448), so the witness does
   not relativize.
The currencies stay split (T7): `sigma*s` and `ell` are description bits; samples and
`O`-queries are actions. No sum.

**Shadow test** (Fig 6 :12-13): the certificate must explain R, not merely exist.
- *Source gate / provenance:* is the certificate from a closure differing from the
  learner's? Yes — a hard-on-average NP language is not derivable from K^t compression
  instruments (T4).
- *Shadow test:* does it explain the No-side universal `forall h`? Only through the
  reduction's No-case correctness. At the unrelativized level this is HN26's proved
  soundness (W1 lines 1857-1893). **At Wee's `O` it is the relativized Corollary 1.4 —
  OWED** (Runs 1450/1451): an `O`-relativizing average-case reduction from
  `DistNP^O not-subset HeurBPP^O` to `(GapLearn^O_{sigma_1}, D^O) not-in HeurBPP^O`, with
  the `K^O` extraction **carried** (O-monotone, T8) and the O-specificity carried from
  Wee's hardness — not authored. The shadow test is currently **unpassed**: no opened
  source supplies the oracle transfer (Run 1451 GAP; `loop_hmx10.md` finds the HMX10 cap
  is a different oracle coordinate).
**Reverser:** a relativized Corollary 1.4 at Wee's `O` would pass the shadow test and make
the oracle witness held; a proof that `GapLearn^O_{sigma_1} in HeurBPP^O` there would
refute it. Both remain open.

### Overall

**The room does not close as DIRECTION WRONG.** Not every candidate is an upper bound or
compressor: two genuine lower-bound certificates exist — the average-case hardness frame
(Q1, correctly aimed, differing closure) and the counting argument (Q3, held but not an
independent import). The first clause of DECIDES fires: the frame, its effect-terms and
its shadow test are named above. But the witness it would supply is **conditional** —
the premise is unconditionally open, and the oracle instance is a CONTACT whose shadow
test is OWED. **No NO-case witness is banked; keep OWED.** This is the registration's
"keep OWED" branch reached by the *first* clause, not by "direction wrong".

---

## BETWEEN-LOOP AUDIT (six questions, in order)

1. **Where did you start, and how far have you come?** Start: Run 1481 left the No-case
   witness "imported from a hardness/measure frame", compression spent, and no frame
   named. Now: the compression closure is confirmed spent (Q2); OUTWARD named the
   average-case distributional-complexity frame with effect-terms and shadow test (Q1/Q6)
   and disposed of the counting, measure and circuit frames (Q3/Q4/Q5). **Narrowed**: frame
   named, shadow test named; the witness itself still unfilled.

2. **What traction has been found?** Held under check: O2' upper/YES-only (Run 1481); No =
   `forall h`; contrapositive necessary-only; Cor 1.4 equivalence (W1); counting argument as
   the per-instance No-certificate (W1 lines 1857-1893); Wee's hard-on-average NP^O∩coNP^O
   language as CONTACT (W2); K^O extraction O-monotone/mis-named (Run 1449); class measure
   trivial (Run 1488); counting and compression share one evidence pool (T6). Refused with
   what refused them: O2' as witness (T3/T7), per-object K^t lower bound (T5/W4), class
   measure (W5), HMX10 cap on CAND-2 as a GapLearn statement (`loop_hmx10.md`, oracle
   coordinate).

3. **What is still open, and what would close it?** (a) Unconditional `DistNP not-subset
   HeurBPP` — closed only by a proof of average-case NP hardness (the root mint; route
   ceiling, no claim made). (b) Relativized Cor 1.4 at Wee's `O` — closed by an
   `O`-relativizing average-case reduction carrying the O-monotone extraction. (c) An
   independent witness source whose evidence pool differs from compression — closed by a
   hardness certificate not built on K/K^t counting. (d) The Kt-specific per-string
   measure — ROOM C's remit; NOT FOUND, never ABSENT.

4. **What did the aggregate surface?** One per line, never merged: (i) certificate
   direction (upper/lower); (ii) provenance (inside/import); (iii) scope (per-instance /
   problem-level); (iv) No-case soundness mechanism (counting + extraction); (v) the
   average-case hardness premise; (vi) the oracle CONTACT at Wee's `O`; (vii) class-measure
   triviality; (viii) evidence-pool overlap of counting and compression; (ix) checker vs
   producer separation; (x) the two currencies.

5. **What is each one's status?** Must remain true: (i)-(iv) structure, (viii), (ix),
   (x). Possibly true: (v) the premise, (vi) the oracle witness conditional on its shadow
   test, (vii) the per-string Kt measure. Excluded: compression as witness, class-level
   measure, circuit lower bound by route ceiling, relativizing PSPACE proof of sigma_1
   hardness (Proposition P).

6. **Which of them is a room?** The possibly-true ones. (v) is the root mint — not a room
   this corridor can close, it is the premise (Run 1494 slot (ii)). (vi) is the
   relativized-Corollary-1.4 shadow-test room (OWED, Runs 1450/1451). (vii) is ROOM C. The
   must-remain-true rows are done; the excluded rows are closed.

---

## FIVE-NAMED-FAILURES CHECK

1. **Rooms that rename a closure.** Closure searched named: compression / upper-bound
   instruments, already spent (Runs 1470/1471/1481 — three passes). Atom hoped for: an
   absence / lower-bound certificate. This room moved OUTWARD and named a different
   closure (distributional complexity). Not a rename. **Pass.**
2. **Anchor read too narrowly.** Currency = description bits (`sigma*s`, `ell`) anchored
   to a hardness premise/counting bound; no formal term demanded of the oracle CONTACT
   (read as a CONTACT, Fig 9 :60), and no citation accepted as a formal kernel receipt.
   **Pass.**
3. **Inert vocabulary.** Each term used earns its place: witness → Fig 9 :19 (provenance),
   filter → Fig 9 :60, evidence pool → Fig 2 :40 / Fig 14 :160, carry-not-author →
   Fig 10 :37-41, two currencies → Fig 12 :125-126, closure/import → Fig 6 :21-23,
   ceiling → Fig 8 :37. "Frame" strains for an oracle/Kolmogorov measure — recorded as
   strain, not used as work. **Pass.**
4. **Pricing that is descriptive.** Prices carry unit, count and source: `sigma*s` and
   `ell` bits (HN26 Def 1.2 / W1 line 163-169); `K(f_T) >= w(T)lambda - 3|z|` from the
   counting argument (W1 lines 1857-1860); two currencies never summed (T7). "Independent
   witness" is priced by shared evidence pool, not asserted. **Pass.**
5. **Repetition as traction.** One loop per distinct question: this is the OUTWARD
   *source* question, distinct from Run 1481's *direction* question and from ROOMS A/B/C.
   Run 1481's direction analysis is carried, not re-derived. Banked gaps are banked once.
   **Pass.**

---

## NEXT PIECE

Named, not run: **pass the shadow test of the named frame** — establish or refute the
relativized Corollary 1.4 at Wee's `O`:

> `DistNP^O not-subset HeurBPP^O ⇒ (GapLearn^O_{sigma_1}, D^O) not-in HeurBPP^O`

with the `K^O` extraction carried (O-monotone, Run 1449) and the O-specificity carried from
Wee's hard-on-average certificate (Run 1450). This is the one piece that converts the
conditional witness into a held oracle witness, and it is the only coordinate on which
the named frame's No-side source can be checked. The unrelativized root mint — slot (ii)
of `the_answer_shape_bound.md`, the universal proof with its witness-side twin — stays
open and is not claimed here.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
