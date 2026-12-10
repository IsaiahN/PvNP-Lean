# Q80 AMENDMENT 1 — THE MINIMAL MACHINE'S STATE-COUNT GROWTH LAW VS N

Written 2026-12-09. Subagent ANALYSIS pass (Run 987's amendment; a light pass
over Run 981/982's banked outputs). This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO LEAN BUILD (the
crash guard). NO heavy re-runs — every number below is a banked field or a
Python-light fit over banked fields, cited inline; the script
`scripts/q80_stategrowth.py` + `q80_stategrowth_out.json` + the unique log
`Temp\opencode\q80_stategrowth_20261209_002344.log` are the receipts. NO P=NP
OR P≠NP CLAIM anywhere — the law is about the TOYS simulator's own footprint;
s = 8 is a CONSTANT; the filters remain filters; the kernel is the arbiter.

---

## The header

```
DECIDES:     the minimal machine's state-growth law, in two parts, per
             width n: (i) the state SIZE is LINEAR in n — a state is the
             partial token (<= 3 bits) + a stack of <= ~n/2 pending frames
             each carrying a 4-bit truth table, <= ~2n bits per state; (ii)
             the state COUNT is GEOMETRIC — the exact class count is
             UNMEASURED (the enumeration is Q80's queued compute leg and
             stays queued), but it is bounded above by the suspended-class
             + 16, whose only measured anchor S(16) = 10,059 sits at 15.35%
             of 2^16, and every measurable footprint quantity of the
             simulator (the accepted population, the census time, the peak
             memory) rides the ~x2.01-2.03/width carrier-population law's
             shadow: log10 A(n) fits x2.0341/width over n = 6..27 with
             R^2 = 0.999911. The simulator's memory bill crosses the
             practical envelope at n ~ 30-32 (Run 929's census edge,
             re-derived for the operator's footprint); the reproduction's
             24-width window sits one to two orders of magnitude under it.
             Per corridor-variant: the admission cost measured so far is
             the POPULATION ratio (V1 91.6%, V2 85.0%, V3 1.8%, V4 56.1%
             of V0 at n = 14), floored below by the shared ftab term — and
             two of the four variants pay a price the ratio does not show:
             V3/V4 BREAK the cap (Run 905's zero-leak protection dies).
HOURS:       ~1.5 (the anchors read: q73_operator_out.json +
             q73_operator_registration.json + watson_q80_minimal.md + the
             record's Run 929/942/944/948 entries; one Python-light fit
             script over the banked JSONs; no reproduction re-runs, no
             builds).
PRIOR CASE:  Run 981/982 (the operator landed: the state = (partial token,
             stack of frames with the completed children's 4-bit tables);
             the reproduction ALL GREEN; elapsed_s = 1,293 banked; the
             knobs' V0-V4 loss rates measured at 6..14); Q80
             (watson_q80_minimal.md: the Myhill-Nerode certificate, the
             per-width minimality theorem, the class-count enumeration
             named the QUEUED compute leg); Run 929 (the census edge,
             MEASURED: peaks 320/902/1,883 MB at 25/26/27, ftab = 8 x 2^n
             bytes = 1.00 GB at 27, the free-RAM envelope crossed at n~31,
             over at 32, time over at 32); Run 944 (C1: the completion as
             a transition system; C5: the serial certification queue as
             the throughput ceiling); Run 948 (the four identities as the
             state-cost invariants); Run 942 (the transformation frame's
             four fields); the ~2.02x/width carrier-population law
             (Run 912/929: the ratio drifting 2.0187 -> 2.0103 over
             19..27).
ANALOGUE:    a pushdown automaton's cost accounting: the machine's per-
             configuration size grows linearly with the input (the stack
             depth), while the number of REACHABLE configurations grows
             exponentially — and the simulator's own memory bill is the
             reachable-set enumeration, not one configuration. Myhill-
             Nerode's index is the state count; the stack's frame size is
             the state size; the two are different currencies and the law
             states each in its own.
LIMIT:       toy scale (widths 1..24 through the banked f; Run 929's
             measurements to 27); THE RUN HOLDS NO PER-WIDTH STATE-COUNT,
             STACK-SIZE, OR MEMORY FIELD — the only whole-run size datum
             is elapsed_s = 1,293 s, and the honest measure of the state
             sizes is DERIVED from the reproduction corpus's structure
             (the accepted populations 6..24 banked verbatim in the census
             JSONs, the suspended class banked at 16 ONLY, the completion-
             transition counts banked at 18/19 ONLY); the class-count
             enumeration and the per-variant state counts are UNMEASURED
             (queued, not run); the crossing projection carries the
             unmeasured per-state retention constant c (the band 28..31
             stated for c in 30..300 B/state; Run 929's own measured
             arithmetic, which needs no c, is the binding number: 31/32).
             No P=NP or P≠NP claim anywhere — the filters remain filters.
```

---

## §0 THE ONE-LINE ANSWER

**The minimal machine's state size is linear in n; its state count is
geometric, riding the ~x2.01-2.03/width carrier-population law's shadow —
and the simulator's own memory bill (the count's bill) crosses the practical
envelope at n ~ 30-32, four to six widths past the reproduction's window.**

---

## §1 WHAT THE RUN ACTUALLY HOLDS (the honest measure, stated exactly)

The amendment's premise says "the operator's run measured the state sizes
per width — read them from q73_operator_out.json". **It did not.** The
banked output's top-level keys are: `registration, operator, reproduction,
corpus, conservation_laws, kit_explained, resisting_layer, leak_prediction,
knobs, elapsed_s, no_p_claims`. Verbatim, over the whole file:

- **per-width state-count fields: NONE.**
- **per-width stack-size fields: NONE.**
- **per-width memory fields: NONE.**
- the only whole-run size datum: **`elapsed_s = 1,293.0` s** (the total; no
  per-width split is banked).

What the run DOES hold, state-relevant and measured:

1. **The completion-transition counts** (`corpus.completion_18/19`):
   1,432 children at n = 18, 2,722 at n = 19 — the operator's own event
   volume, ×1.90/width over the one measured pair.
2. **The knob variants' accepted counts + cap margins, widths 6..14 only**
   (`knobs`, the loss-rate window).
3. **The reproduction asserts**, which pin the corpus structure but not its
   sizes.

**The measure the amendment asked for is therefore DERIVED, not read**: the
per-width size data comes from the reproduction corpus's own census JSONs
(q62/q71/q71b, consumed verbatim) plus Run 929's record entry. THE STATE
COUNT ITSELF (the class count) IS NOT MEASURED ANYWHERE — Q80
(watson_q80_minimal.md §2.2, §4) names its enumeration the QUEUED compute
leg, and this pass does not run it (Python-light over banked outputs, no
re-enumeration of the populations).

---

## §2 THE MEASURED LADDER AND THE FIT (the count-side law)

The accepted population A(n), banked verbatim (q62 `boundary.accepted_banked`
6..17, q62 `census` 18/19, q71 `census` 20..22, q71b `census` 23/24, Run
929's record 25..27):

| n | A(n) | A(n)/A(n-1) | A(n)/2^n |
|---|---|---|---|
| 6 | 24 | — | 0.3750 |
| 7 | 50 | ×2.0833 | 0.3906 |
| 8 | 105 | ×2.1000 | 0.4102 |
| 9 | 224 | ×2.1333 | 0.4375 |
| 10 | 468 | ×2.0893 | 0.4570 |
| 11 | 962 | ×2.0556 | 0.4697 |
| 12 | 1,957 | ×2.0343 | 0.4778 |
| 13 | 3,988 | ×2.0378 | 0.4868 |
| 14 | 8,124 | ×2.0371 | 0.4959 |
| 15 | 16,554 | ×2.0377 | 0.5052 |
| 16 | 33,609 | ×2.0303 | 0.5128 |
| 17 | 68,048 | ×2.0247 | 0.5192 |
| 18 | 137,528 | ×2.0210 | 0.5246 |
| 19 | 277,778 | ×2.0198 | 0.5298 |
| 20 | 560,749 | ×2.0187 | 0.5348 |
| 21 | 1,131,324 | ×2.0175 | 0.5395 |
| 22 | 2,280,240 | ×2.0155 | 0.5437 |
| 23 | 4,592,362 | ×2.0140 | 0.5475 |
| 24 | 9,242,857 | ×2.0127 | 0.5509 |
| 25 | 18,594,632 | ×2.0118 | 0.5542 |
| 26 | 37,394,092 | ×2.0110 | 0.5572 |
| 27 | 75,171,978 | ×2.0103 | 0.5601 |

**THE FIT: GEOMETRIC, with a downward-drifting ratio.** log10 A(n) fits
**×2.0341/width over n = 6..27 (R² = 0.999911, max residual 0.044 dex)**
and ×2.0393/width over the operator's own corpus window 6..24
(R² = 0.999901). This is the ~2.02x carrier-population law's band with its
banked drift: the ratios fall monotonically 2.1333 → 2.0103 across the
ladder, and at scale (19..27) sit in 2.0187 → 2.0103 — exactly the drift
Run 912/929 banked. The accepted fraction A(n)/2^n rises 0.375 → 0.560: the
population is sub-2^n-geometric (the fraction eases upward), which is why
the ratio drifts down. **Verdict: GEOMETRIC, ×~2.01-2.04/width depending on
the window — NOT linear, NOT 2^n.**

---

## §3 THE CLASS COUNT (the minimal machine's states — bounded, not computed)

Per Q80's theorem the minimal machine's states ARE the right-congruence
classes = the distinct reachable truth-table states. What the banked data
supports:

**The upper bound.** The operator's own state definition COLLAPSES
table-equal subtrees: a frame holds `(op, child-count, tab)` — the child's
4-bit table, not the child string. Two distinct completed subtrees with the
same table under the same op give the SAME stack frame — e.g. the and-frame
whose completed child1 is `x0` (prefix `110·010…`) vs the one whose child1
is `or(x0,x0)` (prefix `110·111·010·010…`): same op, same child-count
status, same table `t_x0`, both suspended with child2 pending at n = 13 and
beyond. So `classes(n) < S(n)` whenever table-equal distinct subtrees
exist (from n ~ 13 up), where S(n) = the suspended-class size:

> **classes(n) ≤ S(n) + 16** (the +16 = the terminal classes: the completed
> 4-bit tables), and S(n) ≤ 2^n, so **classes(n) ≤ 2^n + 16** trivially.

**The one measured anchor.** The reproduction's zero-leak assert banks
**S(16) = 10,059** (the suspended class at 16, byte-verified; the
`110010`-prefix suspended class whose depth≤2 pad-completion enumeration
lands exactly at the census cap). The n = 16 trichotomy is banked
byte-equal:

> **33,609 accepted + 21,868 completed-unsat + 10,059 suspended = 65,536 = 2^16.**

So: **classes(16) ≤ 10,075**; S(16) = 15.35% of 2^16 and 29.9% of A(16) —
the "classes ≤ accepted population" relation HOLDS at the one measured
point (10,075 ≤ 33,609) but is NOT derivable in general (S(n) is unmeasured
elsewhere; do not bank it as a law).

**The lower bound (derived from the grammar's rules, not measured).** All
16 two-variable truth tables are realizable as completed subtrees (the
pointwise ¬/∧/∨ closure of {F, x0, x1}), and the and-frame states carrying
each completed child table are pairwise distinguishable (Q80 §2.2 case 2's
construction, anchored by the banked `110010`-vs-`1101000` separation
mechanism in §2.1). So **classes(n) ≥ 16** for the widths where the frames
stack (the construction is rule-level; the enumeration that would sharpen
it is the queued leg).

**THE LAW'S COUNT-SIDE STATEMENT (honest).** The exact class count is
**UNMEASURED — the enumeration stays queued** (Q80 §2.2/§4 named it; this
pass adds nothing). What is measured: the class count's every upper-
bounding footprint quantity — the population it is squeezed under (§2),
the suspended class at the one anchor (15.35% of the cube), the census
time and memory (§4) — all ride the ×~2.01-2.03/width law. The count-side
law is therefore stated as: **geometric of the same band as the population
law, shadowed by it, with the constant unmeasured.**

---

## §4 THE MEMORY BILL (the simulator's own footprint) AND THE CROSSING

**Banked memory: only three points, and they are the census pipeline's,
not the operator's.** q73_operator_out.json has no peak-MB field. Run 929's
record entry measured the census pipeline: **peak 320 MB (n=25), 902 MB
(26), 1,883 MB (27)**, with the **ftab law measured exactly: 8 × 2^n bytes
= 1.00 GB at n = 27** (Run 917's prediction hit to the gigabyte). The
banked compute profile per width (the census JSONs' own fields):

| n | t (s) | source |
|---|---|---|
| 16 | 0.27 (ftab) | q62 boundary.t_ftab |
| 17 | 0.60 (ftab) | q62 boundary.t_ftab |
| 18 | 0.20 | q62 census |
| 19 | 0.44 | q62 census |
| 20 | 0.87 | q71 census |
| 21 | 1.88 | q71 census |
| 22 | 4.10 | q71 census |
| 23 | 7.67 | q71b census |
| 24 | 16.73 | q71b census |
| 25 | 177.2 + 43.9 | Run 929 (ftab + census) |
| 26 | 398.0 + 89.7 | Run 929 |
| 27 | 855.0 + 226.0 | Run 929 |

The census-time ratios ride the same law: ~×2.0-2.2/width through 24,
×2.0-2.6 at 25..27. The operator's reproduction ran widths 1..24 in
**1,293 s total** (banked `elapsed_s`) — carrying the full twelve-assert
reproduction on top of the population legs.

**THE PROJECTION (Run 929's census-edge arithmetic applied to the
operator's footprint).** The operator's working set has two terms, both
measured-shape:

1. **the ftab term**: 8 × 2^n bytes — 0.13 GB at 24, 2.15 GB at 28,
   8.59 GB at 30, 17.18 GB at 31, 34.36 GB at 32 (×2.000/width exactly);
2. **a population-proportional term**: the recursion retains the prior
   width's population to build the next (the memory discipline in
   q73_operator_registration.json: "no full population retention beyond
   the recursion needs") — A(n) × c bytes/state, with **c UNMEASURED**.

Both terms are geometric with ratios 2.000 and ~2.01: the crossing width
is insensitive to c within a factor of 10 — for c in 30..300 B/state the
footprint crosses the observed free-RAM floor (~39 GB of the 55.9 GB Run
929 recorded, never dropped below 39.0) at **n = 28..31**. Run 929's own
measured arithmetic — ftab + the tier storage (1,133,036 / 3,265,163 /
9,346,272 stored at 25/26/27, ×3.09/2.88/2.86 per width), which needs NO
unmeasured constant — puts the 0.75×RAM envelope at **n ≈ 31 (39.4 GB, at
the line), over at 32**; TIME crosses the declared 8-h envelope at 32.
Extrapolating the measured peak sequence (×2.82, ×2.09 at the two measured
transitions) crosses ~39 GB at n ≈ 30.

**THE CROSSING WIDTH: n ≈ 30-32.** The reproduction's 24-width window sits
one to two orders of magnitude under the envelope (ftab 0.13 GB +
population ~0.3-0.9 GB at 24), which is exactly why the 1,293 s run
completed clean. Run 944's C5 caveat frames what sits behind the edge: the
serial certification queue is the throughput ceiling — memory sets where
the census can go, and the serial Lean queue sets how fast any certified
output can follow.

---

## §5 THE PRICE OF ADMISSION (per corridor-variant)

The banked variant data (q73_operator_out.json `knobs`, widths 6..14 ONLY)
covers **accepted counts + cap margins** — the variant STATE COUNTS are
UNMEASURED (the same queued enumeration). The admission cost computed from
what is measured, as the footprint-ratio proxy (the state enumeration is
population-proportional; the ftab term 8 × 2^n is SHARED by every variant —
the demand-side keying — and floors the saving):

| variant | knob perturbed | accepted(14) | ratio vs V0 | cap | the honest price |
|---|---|---|---|---|---|
| **V0-base** | — (the anchor) | 8,124 | 100.0% | HOLDS (c ∈ {2,3,4}) | the banked grammar |
| **V1-no-not-under-not** | alternation | 7,444 | **91.6%** | HOLDS | mild: −8.4% population, cap-safe |
| **V2-F-3bits** | token-leaves (F width) | 6,902 | **85.0%** | HOLDS | −15.0% population, cap-safe |
| **V3-exact-fit-only** | truncation | 148 | **1.8%** | **BREAKS** (maxI = n at 9/11/13/14) | −98.2% population AND the zero-leak law dies |
| **V4-single-var** | token-leaves (var count) | 4,558 | **56.1%** | **BREAKS** (maxI = n at 8 and 13) | −43.9% population AND the zero-leak law dies |

**The admission cost's two lines:** (i) the measured ratio line — V1/V2 buy
a small footprint cut at no cap cost; (ii) the unmeasured-but-floored line
— even V3's 98.2% population loss does NOT buy a 98.2% memory cut (the
shared ftab and the full-cube enumeration floor the bill), and V3/V4 pay a
price the ratio hides: Run 905's zero-leak protection (the cap maxI ≤ n−2)
is exactly what their knob breaks — Run 981/982 §5's finding that the
truncation and var-count knobs are CAP-BEARING. The admission cost is the
memory ratio **plus** the protection lost; the variant state counts that
would make the first line exact are the queued leg.

---

## §6 THE HONEST SCOPE (the simulator's footprint, NOT the carrier grammar's)

1. **The law is the SIMULATOR'S footprint law.** Every quantity fitted in
   §2 and §4 — the accepted population, the census time, the peak memory,
   the ftab — is a bill the ENUMERATOR pays to enumerate. It is the
   automaton-level price of admission for SIMULATING the transformation
   (Run 942's frame), not the carrier grammar's own expressive cost: the
   grammar's objects are the strings and their parses; the simulator's
   objects are the populations and the state classes. The distinction
   matters downstream: a compressed or lazy enumeration could cut the
   simulator's bill without touching the grammar, and the class-count
   lower bound (the mint's true state floor, Q80 §4) is a DIFFERENT
   quantity from the population upper bound fitted here. What this pass
   banks is the upper-bound shadow; the lower bound stays the queued
   enumeration.
2. **The class count is bounded, not computed.** 16 ≤ classes(n) ≤ S(n)+16
   ≤ 2^n+16, one measured anchor (S(16) = 10,059 ⇒ classes(16) ≤ 10,075),
   the collapse argument (table-equal subtrees merge by the operator's own
   state definition), and the enumeration QUEUED. No fitted class-count
   law is claimed — the geometric verdict rides the measurable proxies.
3. **The minimality is per-width** (Q80 §3/§5): the count-side law is a
   law over the per-width minimal machines; the cross-width unification
   stays the open leg Run 944's C1 and Q80 §5 both name.
4. **The crossing width carries one unmeasured constant.** c (the per-state
   retention) is unmeasured; Run 929's constant-free arithmetic (ftab +
   measured tier counts) is the binding number: 31/32. The band 28..31
   across c ∈ 30..300 B/state is stated, not hidden.
5. **No P=NP or P≠NP claim anywhere.** The law is about a toy simulator's
   memory bill and a toy grammar's population count. s = 8 is a CONSTANT;
   the filters remain filters; the kernel is the arbiter; the circle turns.

---

## §7 WHAT THIS ARMS

- **The mint's pre-build costing** gains its scale line: a candidate
  corridor variant's simulation cost is readable BEFORE building — its
  population ratio (§5, measured) times the ×~2.01/width law (§2), floored
  by the shared ftab, against an envelope that closes at n ≈ 30-32 (§4).
- **The queued compute leg is now precisely priced**: the class-count
  enumeration (Q80's certificate leg) at the widths where S(n) is
  measurable (≤ ~24 by the population bill, ≤ ~30 by the memory bill) —
  the enumeration's own cost rides the same law that bounds its answer.
- **Run 944's C5 ceiling is now quantitative**: the serial certification
  queue's throughput ceiling sits behind a memory edge at 31/32 and a time
  edge at 32 — the corridor program's practical width budget, stated.

**The standing rule holds**: no P=NP or P≠NP claim anywhere; the filters
remain filters; the kernel is the arbiter; the circle turns.
