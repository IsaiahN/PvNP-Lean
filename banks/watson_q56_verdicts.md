# Q5–Q6 (TASK C, CATEGORY 3) — THE N-AXIS VERDICTS: the lift's KILLS-preservation at all widths, the exact size invariance, and the F-free extraction's scope

Working dir `C:\Users\Admin\Desktop\decode`. Python ground truth FIRST: `scripts\q56_lift_sweep.py`
→ `q56_sweep_out.json` (logs `q56_sweep_py*.log`; the earlier banked basis `q56_lifts_out.json`,
logs `q56_lifts_py.log`). The prior state: O1 (the size must grow with n) and O3 (no n-uniform
generator for s ≥ 2) REFUTED by the measured lifts (the n=8 strata lift KILLS-verified at n'=9/10/12,
sizes 5/6/10/10 n-invariant); the width-flip O4 kernel-landed (`Q11WidthFlip.olean`). This pass
completes the lift-chain sweep the escalation order names: **the complete width census n' = 9..16.**
No Lean builds. **NO P VS NP CLAIM.**

---

## 0. THE FIVE-LINE HEADER

- **DECIDES**: three things. (1) **The lift's KILLS-preservation holds at ALL widths 9..16 for
  every F-free source (s ≤ 5) — Q5's answer: YES, KIND 1.** The structure: the zero-padding lift's
  killing is width-invariant by TWO lemmas this pass states and verifies — the **tail-irrelevance
  (head-reduction) lemma**: every lifted point has tail digits 0, so a width-n' pattern's tail
  digits in {*, 0} cover identically and tail digits '1' cover nothing; the load max over ALL 3^n'
  patterns EQUALS the load max over the 3^n0 head patterns (the exact structured scan at ANY width);
  and the **transfer lemma**: a width-n' s-term DNF correct on the lifted certificate restricts to
  a correct ≤ s-term DNF at the source width (terms with a '1' tail literal cover no lifted point
  and drop out; tail-pure terms cover a lifted point iff their head-restriction covers the source
  point) — contradicting the source's killing. The ONLY width-dependent ingredient is the value
  partition, measured COMPLETE: A5w/A6w/A7w value-invariant at every width 9..16; **Cert5w also
  invariant at every width 9..16** — its single F-point ('10101100') stays value-FALSE at every
  width (failed-decode at n'=9/10, decodable-UNSAT from n'=11 on: F→D, never a value break). The
  load scans: head load 1.0 = b for all four sources; lift load 1.0 at every width (complete scans
  n'=9..14, sampled-100k at 15/16, plus **one complete 3^16 scan on A5w: load 1.0 — KILLS at n=16
  complete**). (2) **The size invariance is EXACT at every width (Q6, KIND 1):** |lift(A, n')| = |A|
  for every n' by construction, and the measured extraction contrast shows the growth is the
  PIPELINE's, not the existence's: at fixed s the extraction sizes at n=14/16 are 5/5 (s=2), 7/7
  (s=3, vs the lift's 6), 10/10 (s=4), 14/14 (s=5, vs the lift's 10) — the lift beats or ties the
  extraction at every s. (3) **The F-free fixed-width extraction's scope is NARROW — the F-class
  is pervasive in the banked ladders:** the complete provenance census of all 75 banked rungs:
  n=12 — 17 of 19 rungs carry F-class points (the only F-free rungs: s=26, 27, the two unrecorded-w
  rungs); n=14 — 27 of 32 (F-free only s=1..5); n=16 — 17 of 24 (F-free only s=1..7). The F-free
  fixed-width extraction is therefore the LOW-s regime only; every high-s banked witness carries
  failed-decode OFF points, and the lift route (which REQUIRES F-free sources per O4) cannot lift
  any of them.
- **HOURS**: ~1.5h: the value-invariance census (complete — parses only), the load sweep (complete
  scans at n' ≤ 14, sampled at 15/16 with the head-reduction as the exact structured soundness, one
  full 3^16 confirmation), the ladder provenance census (all 9,727 banked points classified).
- **PRIOR CASE**: Q11–Q12's pass (O4 kernel-landed; the falsifier map; the O5 prune-check at s=5);
  the banked lift scans at n'=9/10/12 (`q56_lifts_out.json`); Q1's three-class provenance census
  (D0/D1/F) and its transcription-bug lesson (the lists are the arbiter); run 191's packing-number
  invariant; run 809's Q1 hand-off.
- **ANALOGUE**: the transfer/ padding-invariance pattern of the decode-side substrate (Q1's priced
  asset: `satOfBits (enc f ++ tail) = satF f` — the value half is exactly what the lift needs and
  what O4 shows can FAIL on the F-class); the record's falsifier-as-theorem norm (the flip census
  below CORRECTS a banked interim count — stated, not smoothed).
- **LIMIT**: the lift sweep covers the F-free n=8 sources (s=2..5) and the landed A12w; no s ≥ 6
  F-free source exists in the banked data (the census above), so the s ≥ 6 lift question has NO
  testable instance — it stays OPEN, named (the F-free s ≥ 6 extraction is the missing object; the
  O5 3+-replacement search at s=5 is its nearest neighbor). The sampled scans at n'=15/16 (100k
  random patterns per source per width) carry their own soundness: a sampled PASS is "no refuter
  fired in the sample" — the COMPLETE evidence for the load claim is the head-reduction lemma plus
  the complete scans at n' ≤ 14 and the full 3^16 A5w confirmation. The minDNF(12/14/16) values are
  lower-bounded only (Q2's report) — the size-invariance comparison at the top rungs uses the
  banked witnesses, not exact minima.

## 1. THE TRANSFER STRUCTURE (the theorem-shaped answer, verified)

**The head-reduction lemma (the exact structured scan at every width).** For the zero-padded lift
of any certificate, a width-n' pattern P covers a lifted point x ++ 0^(n'−n0) iff P's head covers x
AND every tail digit of P lies in {*, 0}; two patterns agreeing on the head with tail digits in
{*, 0} cover the SAME lifted points; a pattern with any tail digit '1' covers NO lifted point (and
no lifted OFF point — the tail digits cannot help avoid OFF since every OFF tail is 0). Hence the
load max and the admissibility structure over the full 3^(n') pattern space are EXACTLY the source
window's, and the lifted certificate kills s-term DNFs at width n' whenever the source kills at n0
— the scans at n'=9..16 all return the source's load (1.0 = b for all four sources; measured at
every width, complete at n' ≤ 14 and at the full 3^16 on A5w, sampled-100k at 15/16 for all four).

**The transfer lemma (the DNF side).** A width-n' s-term DNF correct on the lifted certificate:
any term with a '1' tail literal covers no lifted point at all and may be dropped (correctness on
the ON side is unaffected); every remaining term is tail-pure (tail digits in {*, 0}) and covers a
lifted point iff its head-restriction covers the source point — so the head-restrictions form a
correct ≤ s-term DNF on the SOURCE certificate, contradicting its killing. **The value partition
is the only width-dependent ingredient** — measured complete (§2).

## 2. THE VALUE-PARTITION CENSUS (complete: every source point × every width 9..16)

| source | widths 9..16 | the detail |
|---|---|---|
| A5w (s=2) | invariant at ALL | fully decodable (D0) — the prefix-free round-trip |
| A6w (s=3) | invariant at ALL | D0 |
| A7w (s=4) | invariant at ALL | D0/D1 junk-tails — decodable, width-stable |
| Cert5w (s=5) | invariant at ALL | its ONE F-point '10101100': F/False at n'=9,10 → D0/False at 11 → D1/False at 12..16 — class changes, VALUE never |
| A12w (s=12) | **BREAKS at EVERY width 11..16** | the F-class flips: **5 of 13 F-points flip FALSE→TRUE at n'=11; 6 of 13 at every width 12..16** — the flipping set stabilizes: '1011001001', '1011001010', '1011000100', '1110101001', '1111001001', '1011101001' |

**THE RECORD CORRECTION (flagged, per the falsifier-as-theorem norm):** the banked Q11–Q12
interim text says "12 of the 13 A12w F-class OFF points flip FALSE→TRUE at width 12/14". The raw
flip-finder log (`q1112_falsifier_py.log`) shows **12 FLIP LINES = 6 distinct points × 2 widths**
(12 and 14) — the event tally was read as a point tally. The complete census (this pass) gives the
honest counts: **6 of 13 points** at each of widths 12..16 (5 of 13 at width 11), and the SAME six
points. The kernel-landed instance (`width_flip_1011001001`) is unaffected; O4's verdict (the lift
requires F-free sources) stands on either count; the correction narrows the F-class's breaking
power to a measured six-point subset.

## 3. THE MEASURED VERDICTS

- **Q5 (does the n-uniform s-point antichecker exist for s ≥ 2?): KIND 1 — YES for s ≤ 5, at ALL
  widths 9..16, by the lift.** The four F-free n=8 strata lift to every width in the sweep with
  value-invariance complete and load 1.0 = b everywhere (the mass argument s·1 < W transfers
  verbatim). The s=1 canonical set was already uniform in n (banked). **For s ≥ 6 the question
  stays OPEN — and the census names why: no banked s ≥ 6 source is F-free** (n=12: F-free only at
  s=26/27; n=14: only s=1..5; n=16: only s=1..7; n=10: A12w's 13 F-points break every lift, the
  recipe-only strata have no point data). The s ≥ 6 lift route needs an F-free s ≥ 6 extraction —
  the named missing object (Q11's surviving route: the decodable re-extraction variant).
- **Q6 (does witness size necessarily grow with n?): KIND 1 — NO; the size invariance is EXACT
  along the lift, and the measured growth is the pipeline's.** The lift's size is n-invariant at
  every width (5, 6, 10, 10 for s=2..5); the per-window extractions at the same (n, s) are 5/5
  (s=2), 7/7 (s=3), 10/10 (s=4), 14/14 (s=5) at n=14/16 vs the lift's 6 and 10 — the lift is never
  worse and is strictly better at s=3 and s=5. The certified trichotomy (the fixed-n ceiling:
  COLLAPSE at minDNF(n), Q2's report) forces any closed form to be LIFT-SHAPED (n-uniform for
  s < minDNF) AND collapse-aware (no certificate exists at s ≥ minDNF(n)); a closed form whose
  size grows with n contradicts the measured lifts.
- **The F-free fixed-width extraction's scope (the named deliverable): the LOW-s regime only.**
  The complete census: 61 of the 75 banked rungs carry F-class points; the F-free rungs are
  n=12 s={26,27}, n=14 s=1..5, n=16 s=1..7. Two consequences: (i) the F-free extraction route for
  s ≥ 6 has no banked instance — the search for one is the open cell; (ii) the F-class's blocking
  work (O5) is quantified corpus-wide: the failed decodes are the high-s witnesses' ordinary
  citizens, not anomalies.

## 4. WHAT THE N-AXIS HANDS TO THE NEXT QUESTIONS

- To Q7: the antichecker's cover-number reading is unchanged by the lift — the lifted
  certificates are the same incidence structure padded (the head-reduction lemma is the cover
  statement's width-invariance).
- To Q8: the width-invariance of the F-free lifts is the POSITIVE image of the O4 instability —
  the toy's certificate structure is stable under coordinate extension exactly where the value
  partition transfers (the decodable points), unstable exactly at the failed decodes. The
  switching lemma's restriction conditioning has no analogous decodability side-condition (Q8's
  probe).
- To Q3–Q4: the lifted duals are the same LP-dual certificates (the load route) — the n-axis adds
  NO new LP structure; the integrality flicker is a property of the (n, s) cell, not of the width
  axis.

**THE Q5–Q6 VERDICTS: BOTH KIND 1.** The lift's KILLS-preservation holds at ALL widths 9..16 for
every F-free source (Q5: the n-uniform lift exists for s ≤ 5; s ≥ 6 open, the missing object
named); the size invariance is exact and the measured growth is the pipeline's (Q6). The F-free
fixed-width extraction's scope is measured: the low-s regime only, 61 of 75 banked rungs
F-class-carrying. One banked interim count corrected (12-of-13 → 6-of-13 points, the event-tally
misreading), the kernel-landed instance and O4's verdict unaffected.

NO P VS NP CLAIM. Circle.
