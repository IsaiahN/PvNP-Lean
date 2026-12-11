# WATSON RUN: THE E2 C PORT BUILD (the fire handoff's first step: built, wired, acceptance-gated)

Mode: grounded (the build rests on the frozen pre-registration
e2_port_registration.json and the banked gate rows, both re-readable;
the new numbers are this pass's own gate measurements and paired
timings on identical inputs; no census ran; nothing fired).
Date: 2026-12-11. Fired as the fire handoff's first step per
engine24_out.json Run 1176 branch (a): BUILD THE E2 C PORT to the
acceptance gates, or name the exact build obstruction.

Constraints held: the build is NOT the fire (the 24 census does not
launch in this pass; the launch decision stays the main session's);
the acceptance gates ran IN FULL and IN ORDER; bounded runs only (the
14-16 gate populations, the sampled 20-22 cells, the one banked n=23
sample shape; the whole pass 1133.9s); no Lean builds; no new census
run; no fail set banked; the banked instruments consumed read-only
(the q67_final.py exec pattern; scan_rewrite_engine.py imported
unchanged); no existing watson_*/posts file edited; no existing .py
file edited; TETHER_VPVNP_TRANSFER_RECORD.md not written; unique logs
e2_port_*.log in Temp/opencode; no P=NP or P!=NP claim anywhere; no
lower bound against any circuit class; no em-dashes.

---

## THE QUESTION (single, effect terms)

DOES THE E2 C PORT PASS THE R1a/R1b/R1c GATE FORM BYTE-IDENTICALLY,
AND WHAT GATED SPEEDUP DOES IT MEASURE ON IDENTICAL SCAN-ONLY
WORKLOADS - OR WHAT EXACT BUILD OBSTRUCTION STOPS IT? Effect: gates
green + speedup measured -> the port ACCEPTED and the fire handoff
strengthened; any gate failing byte-compare -> the port REFUSED, the
divergence named; no compiler -> the obstruction named.

## SEARCHED, ASKED FIRST (A3)

The frozen design consumed verbatim: engine24_out.json Run 1176 (the
recommended engine E2: the fused C scalar loop carries the
per-frontier-element work [expansion, skip A/L1, probes bincount, skip
B domination CSR, f-gather, frontier rebuild]; the verdict side,
prelude, caps, wave law, banking and gates STAY PYTHON; the
acceptance test the R1a/R1b/R1c gate form; the stale-cursor lesson
carried). The inner loop read in full:
scripts/scan_rewrite_engine.py pruned_cascade_chunk (the 167-line
body: the pair level, the per-level minlist CSR rebuild, the
EXP_CAP/DOM_CUME blocks, the probes post-A convention, the
gathers post-domination convention) and
scripts/scan_rewrite_build.py (chunk_wrap_verdicts +
pruned_census_width + the three gate phases verbatim). The gate form
consumed verbatim from scan_rewrite_out.json: R1a byte-EQUAL 5/5
widths, R1b 58,287 carriers, R1c 3,005 cells + 1,006 fail rows + 5
scaled anchors. The closure searched: no prior row builds the port
(engine24_out.json designed and priced it, never built); the named C
source path scripts/scan_engine_c.c was ABSENT on disk (verified
before the build). The stale-cursor lesson (Run 1161's per-bank state
dicts clear keys per bank) is carried as an instrument discipline in
the harness's partial_bank (state.clear() per bank).

## THE BUILD OBSTRUCTION CHECK, NAMED AND CLEARED

No C compiler on PATH, no MSVC, no Windows Kits, no BuildTools
(checked before the build; the standard install roots). CORRECTION,
banked on the deeper sweep's return: the machine DOES carry bundled C
compilers the standard-roots check missed - clang.exe inside the Lean
toolchains (C:\Users\Admin\.elan\toolchains\leanprover--lean4-*\bin)
and tcc.exe in the unsloth triton runtime. The frozen
pre-registration's claim ("no cl/gcc/clang/zig/rust on PATH and no
MSVC or Windows Kits installed") is true as scoped and false as an
absolute machine claim; the scoping error is the correction's
payload. The disclosed ziglang route STANDS as used: it was stated in
the frozen registration before use, it built the port, and the gates
ran against its output. A re-compile with the on-machine clang is an
available alternative toolchain and is unverified (the
reproducibility open item below covers it).

## THE PORT'S ARCHITECTURE (the frozen pre-registration, consumed)

- ONE C entry point cascade_run(n, K, zi, comp, bf, max_size, ...):
  the exact pruned_cascade_chunk semantics per carrier, scalar,
  carrier-major: the comp bits extracted in increasing-bit order (the
  banked BV); level 2 = all C(c,2) pairs, probes and gathers each +=
  C(c,2), realized pairs appended to the minlist and recorded into the
  A adjacency row (both directions, the level-2 realized pairs only),
  unrealized pairs pushed to the frontier with ridx; levels s = 3..
  max_size: per frontier element, candidates jj = rmax+1..c-1, cand =
  m | bv[jj]; skip A drops BEFORE the probe count; skip B is the
  domination subset test against the carrier's accumulated minlist;
  the f-gather splits realized (new minlist entry) from unrealized
  (new frontier); an empty frontier ends the levels.
- THE FUSED-DOMINATION EQUIVALENCE, banked before the gates: the C
  scan tests each candidate against ALL entries accumulated so far
  (levels 2..s), while the numpy engine rebuilds the per-level CSR
  from levels 2..s-1; same-level entries cannot dominate (equal
  popcount, a subset implies equality, and each mask is enumerated
  exactly once), so the survivor sets are identical.
- THE PYTHON-C BOUNDARY: IN = the carrier rows (zi, comp int64), the
  bf table (uint8 2^n, shared read-only), max_size. OUT = the minlist
  (owner, mask) pairs and the per-carrier probes/gathers counts. THE
  VERDICT SIDE NEVER CROSSES: chunk_wrap_verdicts, the verdict engine
  (with the banked max_matching_exact correction), the prelude, the
  chunk caps, the wave law, the banking and the gates stay Python.
- THE DETERMINISM CLAUSE: integer-only arithmetic in C exactly where
  the Python is integer-only; no floating point anywhere in the scan;
  byte-identity REQUIRED and checked per gate, never assumed. The
  minlist emission order (carrier-major in C vs per-level in numpy)
  is neutralized by the wrapper's stable re-sort on the (owner, mask)
  key, a total order.
- THE HARNESS: scripts/e2_port_gates.py (a NEW file; nothing existing
  edited). The gates run IN ORDER: R1a first, then R1b, then R1c; a
  later gate never runs past a failed earlier one.

## THE GATES, IN ORDER (all green; nothing stopped)

- R1a (the full-ftab byte-compare, the ground has not moved):
  byte-EQUAL 5/5 widths - 14 (0.26s/0.16s), 15 (0.27s/0.28s), 16
  (0.57s/0.73s), 23 (89.39s/79.23s), 24 (128.66s/124.36s). GREEN.
- t1 (the timing beside R1a, at census conditions): the banked n=23
  depth-4 stride sample verbatim (8,001 carriers, stride 574). FIRST
  the port check: per-carrier probes C == Python TRUE (51,273,428
  probes BOTH engines, byte-equal per carrier). THEN the timing, kept
  per object and never averaged: C 1.063s = 48.237M probes/s vs
  Python 33.133s = 1.548M probes/s on the same inputs this pass ->
  wall ratio x31.17; vs the standing banked pass-1 class 1.756M/s ->
  x27.47. GREEN (the class is a measurement row, not a gate).
- R1b (the C scan vs the banked PATH N, ENTIRE populations, full
  depth): 8,124 + 16,554 + 33,609 = 58,287 carriers byte-identical
  (minlists in the PATH N canonical order + every verdict field); the
  aggregates (fail, satisfied, multi, ge3, the path and size
  histograms) EQUAL to the banked rows; the s1 histograms equal the
  banked Ihists (the free cross-check); the PATH N reference probes
  and fails re-asserted equal to the banked rows this pass (30,493,360
  / 18; 126,190,640 / 76; 519,201,432 / 279). Walls: the reference
  3.88/11.21/32.20s; the C scan 0.26/0.99/4.32s; the verdict side
  0.27/0.75/2.43s (Python, unchanged). GREEN.
- R1c (the C scan vs the banked PATH R engine, the sampled cells at
  the banked depths): 1,001 + 1,001 + 1,003 = 3,005 cells
  byte-identical (minlists, per-carrier probes, verdicts); the
  Python-cascade probes equal the C probes on every cell (a second
  port check per width); 320 + 300 + 386 = 1,006 non-completed
  fail-cell rows byte-equal to the banked rows (0 correction-
  explained, 0 mismatched); ALL 5 scaled candidates reproduced (the
  tau=nu anchors, Run 912 verbatim). Walls on the cells: the banked
  PATH R engine 12.70/3.44/3.10s; the C port 0.30/0.13/0.16s; the
  Python cascade 13.22/2.48/3.22s (C vs Python x43.76/x19.65/x20.39).
  GREEN.
- t2 (the paired scan-only walls on the 14-16 full populations,
  identical chunk selections): probes byte-equal per engine pair at
  every width (22,459,047; 90,648,904; 365,164,116); C 0.23/0.95/4.04s
  vs Python 10.03/43.78/207.17s -> x43.7 / x46.0 / x51.31. GREEN (a
  measurement row, not a gate).

## THE ADJUDICATION

THE PORT IS ACCEPTED: no build obstruction, R1a/R1b/R1c all green with
zero mismatches, and the per-carrier probe counts byte-equal against
BOTH banked engines (PATH N at 14-16 full depth, PATH R at the 20-22
samples, the Python cascade at the census-conditions sample).

THE GATED SPEEDUP (the reverser (i) check): the census-conditions
class is 48.237M probes/s -> s_C = x27.47 vs the standing banked
1.756M/s class (x31.17 same-pass paired). THE REVERSER DOES NOT FIRE:
the speedup is far above the ~4x floor. Banked as a prediction MISS in
the favorable direction: the frozen s_C band was 4-20x central 10x;
the measured x27.5-31.2 lands ABOVE the band's top (never averaged,
never widened; the band priced the numpy dispatch+temporary overhead
conservatively). The R1b/t2 readings (x43.7-x51.3) and the R1c
readings (x19.7-x43.8) are different loop regimes at different depths
and are kept per object, never blended into one number; the pricing
term is the census-conditions row only.

THE ENVELOPE RE-PRICED from the measured class (the terms the frozen
row committed, with the scan term replaced by measurement):
- T_scan_C = P24 / 48.237M/s: 0.357h (P24 low 6.2e10) / 0.449h
  (central 7.8e10) / 0.547h (high 9.5e10) - the priced band was
  0.49-3.76h central 1.23h.
- The verdict-satisfied term unchanged: 0.7-5.0h central 0.89h
  (v = 0.530 ms measured, the band upper 5.7x the measured mean).
- The fail tail unchanged: 0.04-4.9h central 0.04h (dv UNMEASURED, the
  widest single unknown).
- Bookkeeping 0.025h; overheads 0.7h.
- CENTRAL ENVELOPE 2.10h (the priced row was 2.9h; both inside the
  <= ~8h window).
- The single-adverse faces: the verdict at its band upper -> 6.21h
  INSIDE; the fail tail at its band upper -> 6.96h INSIDE; P24 high ->
  2.20h INSIDE. The scan term is never the adverse driver: its whole
  measured band is 0.36-0.55h.
- The joint-worst stack (all adverse at once) 11.2h, OUTSIDE and named
  (the priced stack was 15.3h; the improvement comes entirely from the
  measured scan class).

THE CO-DOMINANT TERM IS NOW THE VERDICT SIDE (0.89h central vs the
scan's 0.45h): exactly what the frozen design priced ("the verdict
side becomes the co-dominant term if only the scan is ported; ported
only if the measured term breaks the window"). Its adverse face stays
inside the window, so NO verdict port is named. The fail tail (dv)
remains the widest unknown; the named next instrument stays the
fail-targeted ledger on the banked 23 fail JSONL
(scan_rewrite_leg_fails_n23.jsonl is present in decode root, 146,823
rows incl. the duplicated-run rows; the DISTINCT z set 132,459 is the
banked fail set).

## THE FIRE HANDOFF (unchanged office, strengthened envelope)

THE FIRE DECISION IS THE MAIN SESSION'S. This pass BUILT and GATED;
the 24 census does not launch here. The launch gates: the acceptance
gates passing (now DONE, this pass) AND the w22 merge freeing the
cores (the main session's condition, untouched here). Reversers
standing: (i) the speedup below ~4x - REFUTED this pass at x27.5-31.2
measured; (ii) the ge3 verdict mean at 24 landing >= ~4x the 23
measured mean (a 24-sample ledger settles it); (iii) the fail-verdict
tail measured >= ~60 ms/call (a fail-targeted ledger on the banked 23
fail JSONL settles it). Cost if wrong: a wrong port is caught by the
gates before any census (reversible; the banked engines unchanged); a
census fired on a wrong envelope is bounded by the wave law and the
session guard.

## THE FULL-FIGURE CENSUS (all 15, simultaneously)

| figure | governing line (verbatim) | how the ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." :22 "Aggregating across slots is how a live signal disappears into an average." :28 "The gap is measured per object, not per step." | every reading is per object: the speedups kept per regime (t1 census conditions, t2 full-depth 14-16, R1c cells) and never averaged; the per-carrier probes compared per carrier, not as totals alone; the one anomalous class (the Python pass's 1.548M vs the standing 1.756M) carried as its own row, not blended. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." :42 "Buy independence in proportion to the cost of being wrong." | the anchors are the banked rows and the byte-compares: the R1a ftab (the f's ground), the R1b/R1c banked engines re-run on the same cells, the 23 fail JSONL; none moves because the port wanted to pass; the C-vs-numpy compare is the independent instrument pair on identical inputs. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." :29-30 "Before asking whether a system is good, ask which link it currently stops at." | the break was located before the build: the scan side was the priced bottleneck; the verdict side and the fail tail were measured/named first and are now the co-dominant terms, and this pass does not touch them (optimising the working scan link further buys nothing against the verdict term). UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." :24 "downward: something that makes the next search cheaper." | the pass banks a METHOD (the port, the harness, the fused-domination equivalence argument, the ctypes ABI) and consumes the banked rows as head starts; no census number is replayed. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." :65-66 "make the sought-for shape an ORDINARY TERM." | support (Run 1176's branch (a) is the banked demand), reachability (the port composes the banked cascade's exact semantics in C - no atom imported), novelty (SEARCHED first: no prior build of the port); the sought-for shape (gates green + speedup >= 4x) was bound in the frozen registration as an ordinary term, refusable by the gates. UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." :48-49 "more search at the same reach: is it in here and unfound?" | the port is improved FROM the returning instrument (the numpy cascade, byte-for-byte semantics), not built from a description; the closure was searched first and the port's absence banked before the build. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | this room differs from the pricing pass's room: that pass surfaced "the port is designed and priced, never built" as the residual; this room's whole design is the build + the gates, not a re-pricing. UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts." | the joint-worst stack landing outside is unreachable-at-budget, priced and named, never an absence claim about the census; the speedup band miss is reported, not hidden. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? ... Split it rather than search." :43 "The verdict tells you to leave. The lookup tells you where to go." | ONE well-formed question per loop: the build pass answers only the port question; the dv measurement and the 24 launch are separate well-formed questions for their own loops. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | the port does not certify itself: the gates are the banked engines' own outputs re-run on identical inputs, the verifier is the comparison, not the port; the provenance chain (registration -> C source -> DLL -> harness -> logs -> JSON) is banked; the ground remains the banked rows. UPHELD |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone." :70 "A test harness is a substituted habitat." | the measured classes are properties of the port AND this machine's memory hierarchy; the 8,001-carrier sample is a substituted habitat for the census and is banked as a consistency class, never as capability; the census itself is not claimed anywhere. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information." :125-126 "A composition costs in two currencies, and they do not add." | the port carries its bonds explicitly: the fused-domination equivalence (why the fused scan equals the per-level CSR), the emission-order neutrality argument, the stale-cursor discipline, the ABI contract - not just an op list; the two currencies held apart: the build's lines price BITS, the census's probes and wall price ACTIONS, never summed. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." :127-130 "A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term." | no seventh engine arranged: the port composes the record's own kinds (the banked cascade semantics in C, the banked verdict side unchanged, the banked gate form re-run); every row carries its lineage (the frozen registration, the C source, the DLL, the harness, the log, the JSON). UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." :73-74 "Negation is the refusal of a claim." | the refusals are explicit: this run REFUSES the priced s_C band as binding (the measurement landed outside it and the miss is banked), refuses to launch the census (not this office), refuses to port the verdict side (its face stays inside the window), and refuses to claim the fail tail measured. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | the grounds named per claim: the R1a ftab equality, the banked engine outputs re-run on identical inputs, the per-carrier probe equalities, the 23 fail JSONL - all re-readable, frame-independent. UPHELD |

No figure is silent on this question's quantities after the census.

## THE ROWS (four-column)

| loop | question | verdict | reversed by |
|---|---|---|---|
| 1 (SEARCHED) | is the port already built in the closure, and what does the frozen design demand | no prior build; the frozen design names the fused C scalar loop, the Python side, the R1-form gates, the stale-cursor discipline; the named C source path absent on disk; the compiler obstruction found and cleared by the disclosed ziglang route | a banked row surfacing an existing port build (the closure re-searched on any new bank) |
| 2 (R1a) | has the f's ground moved | byte-EQUAL 5/5 widths (14/15/16/23/24) | any byte mismatch at any width (the ground re-keyed, every row re-priced) |
| 3 (R1b) | does the C scan reproduce the banked PATH N on the ENTIRE 14-16 populations | 58,287 carriers byte-identical (minlists + every verdict field) + the aggregates EQUAL + the s1/Ihist cross-check + the reference probes/fails re-asserted | any byte mismatch at any carrier (first_mismatch banked, the port refused) |
| 4 (R1c) | does the C scan reproduce the banked PATH R engine on the sampled cells at the banked depths | 3,005 cells byte-identical (minlists, per-carrier probes, verdicts) + 1,006 fail rows byte-equal + all 5 scaled anchors reproduced | any byte mismatch at any cell |
| 5 (the timing) | what gated speedup does the port measure on identical scan-only workloads | census conditions (t1): 48.237M probes/s -> x27.47 vs the standing class (x31.17 same-pass), the per-carrier probes byte-equal first; t2 full-depth: x43.7/x46.0/x51.31; R1c cells: x43.76/x19.65/x20.39; kept per regime, never averaged; the priced 4-20x band missed HIGH, banked as a miss | the reverser (i) is REFUTED (>= 4x holds with margin); any re-measurement landing materially lower on a quiet machine |
| 6 (the adjudication) | is the port accepted and what does the envelope re-price to | ACCEPTED (no obstruction, all gates green); T_scan_C 0.36-0.55h measured; the central envelope 2.10h inside; every single-adverse face inside; the joint-worst stack 11.2h outside and named; the verdict side is now the co-dominant term and stays Python | the reversers (ii)/(iii) (a 24-sample ledger; a fail-targeted ledger on the banked 23 fail JSONL) |
| 7 (the handoff) | does the census fire | NO: the build is not the fire; the launch decision is the main session's, gated on the gates (now green) AND the w22 merge freeing the cores | the main session's own fire discipline |

## WHAT I DO NOT KNOW, AND THE CLOSURE SEARCHED

- The fail-verdict tail (dv) is UNMEASURED: the widest single unknown
  in the envelope (priced 0.04-4.9h). The named next instrument is a
  fail-targeted ledger on the banked 23 fail JSONL (present in decode
  root); it is a new pre-registration, not this pass.
- The ge3 verdict mean at 24 is a projection (the 23 measured mean x
  the width trend), not a measurement; a 24-sample ledger settles it.
- The measured speedup is THIS machine's, on a machine under normal
  session load; a quiet-machine re-measurement could move the class
  either way (the pass-1 standing 1.756M/s vs this pass's Python
  1.548M/s on the same sample shows the load variance band, ~13
  percent, carried per row, never averaged).
- Whether the verdict side would need a port at the 24 width is
  unmeasured (the 23 ledger's 0.530 ms/call mean x the width trend is
  the standing projection; its adverse face stays inside the window).
- The ziglang toolchain is a third-party wheel pinned by PyPI at
  install time; a reproducibility re-compile on another toolchain is
  unverified (the C source is plain C99, no compiler-specific
  constructs beyond int64 stdint types).
- DLL PROVENANCE, disclosed: the first-built DLL disappeared from disk
  after the gated run completed (most consistent with an antivirus
  quarantine of a fresh unsigned DLL; nothing in this pass deletes
  it). The gates ran against the first build while it was present; the
  row results stand on the logged outputs. The DLL was rebuilt from
  the banked C source after the run and verified to load (231,424
  bytes vs the first build's 219,648: the toolchain does not produce
  byte-identical binaries across builds, so the gates certify the
  SEMANTICS, not the DLL bytes; any rebuilt DLL must re-run the gate
  form before it is consumed). The harness re-compiles automatically
  if the DLL is absent (PHASE 2).
- The build-obstruction row is corrected by the late compiler sweep
  (see the section above): bundled clang (Lean toolchains) and tcc
  (triton) exist on the machine outside the standard roots; the
  ziglang build route stands as used and disclosed; a cross-toolchain
  re-compile + re-gate is unverified and available.
- Searched closure: engine24_out.json (the frozen design + the
  completion), watson_engine24.md, watson_scan_rewrite.md (Run 1161's
  gates + the stale-cursor lesson), scan_rewrite_out.json,
  scan_rewrite_registration.json, q67_band_out.json, q61_cap_out.json,
  q71_scaled_out.json, scan_rewrite_engine.py + scan_rewrite_build.py
  (read in full), engine24_micro.py (the t1 sample's provenance), the
  three engine24 logs. No fresh world sources: the question is
  record-internal and the record's own instruments answered it.

## SOURCES

- e2_port_registration.json (the frozen pre-registration) +
  e2_port_out.json (this pass's bank)
- scripts/scan_engine_c.c + scripts/scan_engine_c.dll (the port, built
  this pass) + scripts/e2_port_gates.py (the harness, new)
- scripts/scan_rewrite_engine.py + scripts/scan_rewrite_build.py (the
  banked engine + harness, consumed read-only), scripts/q67_band.py
  (the banked verdict + PATH N/R engines, exec'd read-only),
  scripts/wf_v3_attempt.py (the banked f, consumed verbatim)
- engine24_out.json + watson_engine24.md (the frozen design), 
  watson_scan_rewrite.md + scan_rewrite_out.json (the gate form),
  q67_band_out.json + q61_cap_out.json + q71_scaled_out.json (the
  banked rows), scan_rewrite_leg_fails_n23.jsonl (the 23 fail rows,
  the named dv instrument's input)
- Log: Temp/opencode/e2_port_20261211_072318.log (this pass, 1133.9s)

NO P=NP OR P!=NP CLAIM ANYWHERE. No lower bound against any circuit
class. The filters remain filters. The port is built, gated and
accepted; the census is not fired in this pass. Circle.
