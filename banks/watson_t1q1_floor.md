# T1-Q1 — THE INFORMATION-THEORETIC FLOOR ON THE WITNESS-FORWARD ENCODING

```
DECIDES:     if the computed floors fit inside n <= 16 under the falsifier's
             admissible classes -> the v2 freeze PROCEEDS AS ENGINEERING (the
             pricing question is not a theorem-shaped obstruction), with two
             pre-freeze amendments declared BEFORE the run (the L6 rewording;
             the length-14 S3 lift). If a class's floor exceeds 16 -> Trap B
             is STRUCTURAL at that class and the freeze stops for a
             theorem-shaped reason. VERDICT DELIVERED BELOW: FITS.
HOURS:       this pass: one session (the floor arithmetic banked in
             scripts/wf_t1q1_floor.py -> scripts/wf_t1q1_floor_out.json,
             exact over the complete banked Run-865 census). No builds.
PRIOR CASE:  Run 865 (watson_witness_forward.md: Trap B at the window step,
             the 5-bit pricing datum, S1/S2/S4 clean); the v2 design pass
             (watson_wf_v2_design.md: the four candidates priced, L6 declared
             with a proof shape THIS PASS TESTS — and corrects); Q7
             cover(A_s) = s+1 TIGHT (the zero-slack signature).
ANALOGUE:    Kraft's inequality itself: a prefix code is a filing system with
             a fixed shelving budget — shortening one label lengthens
             another. The toy's code has ZERO slack (sum = 1 exactly), so
             every "cheaper constraint" is paid by a dearer formula. The
             merge route pays nothing because it does not buy: it carries w
             in structure the carrier already owns.
LIMIT:       all arithmetic EXACT over the complete banked census (1348
             pairs, same-basis anchor 1348/1348, 400/400, 80/80 emitted
             carriers string-exact); per-objective minima EXACT over all
             prefix-code length allocations (completeness by domination
             bounds, asserted in the instrument). The yield columns (|I|,
             min-hit, P) of new carriers are NOT computed here — the
             registration-first freeze. NO P=NP OR P!=NP CLAIM — the floor is
             about the TOY's encoding; the filters remain filters. Circle.
```

Written 2026-12-07. Subagent pass executing T1-Q1 — the sharpest question on
the board, asked BEFORE the v2 registration freezes. Consumed:
`watson_witness_forward.md` (Run 865 in full), `watson_wf_v2_design.md` (the
v2 design pass's pricing tables and its declared lemma L6),
`watson_halvin_unbundle.md` (§7 falsifier, IN FULL, binding),
`scripts/wf_v2_pricing.py` / `..._out.json`, `wf_attempt1_out.json`. Receipt
produced: `scripts/wf_t1q1_floor.py` -> `scripts/wf_t1q1_floor_out.json`.
This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session
stamps). NO LEAN BUILD. NO P=NP OR P!=NP CLAIM.

---

## §0. THE QUESTION, PRECISED

"Is there an information-theoretic floor on the encoding — a provable minimum
number of bits ANY prefix-free, decode-unique encoding must spend per
witness-bit constraint — and does that floor fit inside n <= 16?"

The question hides a quantifier that must be made explicit before it can be
answered, because the Run-865 bank has TWO layers with different revision
costs (the design pass's own first finding, made exact here):

- **CLASS 2 (corpus-anchored).** The landed parse/decode semantics
  (parseLenF/decode) are fixed — the carrier f_n is DEFINED by them, and every
  banked receipt (the certified window, the minDNF floors, Q7's tightness,
  Run 865's 80 S2 receipts) is certified against THAT f. In this class the
  per-tree pricing is UNIQUE (proved below), so "any encoding" collapses to
  one member.
- **CLASS 1 (pure).** Any prefix-free, decode-unique encoding of the toy's
  formula language — the corpus's own code is one member among all
  Kraft-feasible atom codes. The round-trip certificate is required on the
  emitted instances; dedicated negated-var atoms are allowed.
- **CLASS 3 (Layer-E structural).** The corpus's own code, the remake GRAMMAR
  free — the merge route (the v2 design's C3b). No code change at all.

The floor is computed per class; the verdict compares each against the
window's budget (n <= 16).

## §1. THE REFUTER (frozen BEFORE the floor computation)

Frozen in the instrument's docstring before any floor number was computed
(scripts/wf_t1q1_floor.py, header block):

- **(R1) the PREFIX-FREE ROUND-TRIP CERTIFICATE**: a claimed pricing scheme
  must exhibit an atom code that is prefix-free AND encode/decode round-trips
  on the emitted instances (decode(enc(T)) = T, full parse consumption).
- **(R2) the floor arithmetic**: the claimed cost must be >= the computed
  floor.
- **(R3) the decode-uniqueness kill**: a scheme that achieves its price only
  by WEAKENING DECODE-UNIQUENESS — w not recoverable from the decoded tree
  (per-T w-injectivity failure) — DIES.

R3 was designed to catch exactly the scheme the design pass priced as C2 (the
leaf-fold); the receipts in §5 fire it.

## §2. THE GROUND TRUTH (the same-basis anchor)

The instrument copies the banked Run-865 instrument VERBATIM
(parse/satisfiable/encode/CENC/z_head_of) and re-derives the baseline before
any floor is computed:

- census 1348/1348 pairs; in-window 400/400; out-of-window 948/948;
- the 80 banked emitted carriers reproduced STRING-EXACTLY (80/80);
- per-w pairs (1,1): 481, (1,0): 337, (0,1): 337, (0,0): 193 — w-diverse 867.

Every number below is exact over this census or exact over prefix-code length
allocations (Kraft's theorem: a prefix code with lengths l_1..l_m exists iff
sum 2^-l_i <= 1; unread atoms can be pushed arbitrarily deep, so the exact
feasibility condition for a set of read atoms is sum 2^-l < 1; the
completeness of each capped enumeration is asserted via a domination bound —
any allocation with a read atom beyond the cap has objective above the found
minimum, checked in the instrument).

## §3. THE KRAFT AUDIT (the alphabet's constraint — recursion sub-question 2)

- The toy's atom code (false=2, v0=3, v1=3, NOT=2, AND=3, OR=3) has Kraft sum
  **exactly 1** — **TIGHT**. Its atom code is prefix-free, and its
  tree-encoding set is prefix-free over the census (0 violations).
- The C1 re-root (8 atoms, all 3 bits) is also Kraft-tight.
- **THE NO-FREE-SLOT LEMMA (proved)**: a Kraft-tight code admits no in-code
  re-pricing — shortening ANY single codeword raises the sum above 1. This is
  the design pass's "no free prefix slot" finding, now a theorem: within the
  corpus's own code, the 5-bit price of the 0-witness-bit constraint CANNOT
  be reduced; only a re-root (Layer L) can reduce it.
- **The mandatory alphabet**: all SIX atoms occur in the census trees
  (frequencies: NOT 732, v0 504, v1 504, false 500, OR 116, AND 44) — every
  one is mandatory for the round-trip certificate. There is no smaller
  alphabet to price against.

## §4. THE FLOOR DETERMINATION

### 4.1 Class 2 (corpus-anchored): the floors are UNIQUE, and the append obstruction is a theorem

**The minimality lemma (proved + verified 1348/1348)**: the corpus parse's
node triggers are exactly the atom codewords, so for any decodable string s
whose parse is T, the consumed prefix is enc(T) and len(s) >= len(enc(T)) —
the canonical price IS the per-tree floor. Hence:

- **floor(C_1) = 3, floor(C_0) = 5** — uniquely, per decoded tree. In this
  class "any encoding" = the corpus's own, and the pricing is what it is.
- **THE APPEND OBSTRUCTION, AS A CLASS THEOREM**: any both-bits w-injecting
  append remake has length >= 6 + min|enc(T)| + |C_{w0}| + |C_{w1}| with
  min|enc(T)| = 3 over w-diverse census T's, giving per-w minima
  (1,1): 15, (1,0): 17, (0,1): 17, (0,0): 19. **Every w containing a 0-bit
  EXCEEDS 16.** Run 865's window obstruction is not an artifact of one
  construction — it is a theorem of Class 2 append remakes.

### 4.2 Class 1 (pure): the 5-bit price is NOT a floor — but the HOST frontier closes the re-pricing routes

Exact minima over ALL prefix-code length allocations (both shapes; witnesses
banked in the JSON):

| quantity | 6-atom shape | 8-atom shape | corpus (toy) | C1 re-root |
|---|---|---|---|---|
| 0-bit constraint floor (¬v_i's own price) | **3** | **1** | 5 | 3 |
| 1-bit constraint floor (v_i's own price) | **1** | **1** | 3 | 3 |
| pair floor (the two values MUTUALLY distinguishable) | **3** | **2** | 5 (max of 3/5) | 3 |
| ¬false's own price | 3 | 3 | 4 | 6 |
| cheapest w-diverse remake floor, (T=v0, w=(1,0)) | **13** | **9** | 17 | 15 |
| host (T=¬false) append form, w=(1,1) | 15 | 15 | 16 | 18 |
| host, w=(1,0) | 17 | 15 | 18 | 18 |
| host, w=(0,0) | 19 | 15 | 20 | 18 |
| **host, max over ALL FOUR w** | **19** | **17** | 20 | 18 |

Four findings, each exact:

1. **The 5-bit price is NOT an information-theoretic floor.** Within the
   language's own shape (6 atoms), the pure floor of the 0-bit constraint is
   **3 bits** (witness: NOT=1 bit, v0=2 bits, Kraft 3/4, everything else
   deep — a real, tight, decode-unique code). L6's stated proof shape
   ("the three leaves force >= 2 bits each... every arrangement lands ¬v at
   5") is **refuted**: leaves can be priced {1,2,3}-deep, and the exhaustive
   minimum is 3. With dedicated negated-var atoms (8-atom shape) the floor of
   a single constraint value is **1 bit** and the PAIR floor (both values
   mutually distinguishable, decode-unique) is **2 bits** — two 1-bit
   codewords would exhaust the tree, so 2 is the true pair floor.
2. **Mutual distinguishability (the decode-unique condition) is not the
   binding constraint**: the pair floor (2-3 bits) sits far below every
   realized price. Position recoverability is FREE under any fixed remake
   grammar (the parse + the declared rule recover it at 0 bits).
3. **The Shannon datum**: the w-payload's entropy over the census is 1.932
   bits JOINT (H(w0) = H(w1) = 0.967) — under 1 bit per constraint slot —
   against the toy's realized average of 3.79 bits/slot. The gap is not
   information; it is the price of carrying the constraint as formula
   structure inside a shared Kraft-tight alphabet. The merge carries it at
   ZERO marginal bits.
4. **THE HOST FRONTIER THEOREM (the pass's load-bearing negative)**: min over
   all 6-atom codes of max_w H(T=¬false, w) = **19**; min over all 8-atom
   codes = **17**; both EXCEED 16. **No re-priced prefix code hosts the
   killing's append form with FULL w-diversity inside the window.** The
   per-constraint savings a re-root buys are paid out of the same Kraft
   budget that prices the host's own atoms (¬false, the AND overhead, the
   var leaves) — the zero-sum trade lands above the window in every
   allocation. The joint route (re-root AND merge) is checked too: the four
   worked-example merge TREES priced under C1's lengths come to
   18/15/18/18 — three of the four leave the window. The re-pricing routes
   are closed twice over: by the bank-void (Layer L, below) AND by the
   frontier.

### 4.3 Class 3 (the merge, at the corpus's own code): the floor MEETS the window exactly

The C3b rule re-run over the complete census (the banked pricing engine,
verbatim): **680/1348 in-window** (400 append-stability + 280 merges),
**255/867 of the w-diverse pairs**, **all four witness values in-window on
the killing's own host at n* = 16 EXACTLY** — the worked example verified
cell by cell (length, full parse consumption, wired truth table, round-trip
0/280 merged cells, per-T w-injectivity 0 violations / 118 checks,
construction-level responsiveness 465142/465142 inherited from the banked
receipt). The floor MEETS the budget with ZERO slack — the Q7-tight signature
replicated in the pricing itself.

### 4.4 THE VERDICT ON THE QUESTION ASKED

**THE FLOOR FITS.** Per the question's own arithmetic (per-constraint floors
+ fixed overhead vs n <= 16):

- corpus-anchored append: 6 + 3 + 3 + 5 = 17 > 16 for every 0-bit w —
  EXCEEDS, as a theorem of that class (this is precisely Run 865's banked
  obstruction, now proven rather than observed);
- pure class: 13 (6-atom) / 9 (8-atom) for the cheapest w-diverse remake —
  FITS with room to spare;
- corpus-anchored merge (the class the v2 freeze actually runs in): **16
  exactly, for all four witness values, on the killing's host** — FITS at the
  boundary.

**Trap B is NOT structural at the encoding layer.** The 5-bit obstacle was
never an entropy bound; it was the corpus code's Kraft-tight allocation
interacting with the APPEND grammar. The information-theoretic floor sits
BELOW the window in the pure class, and the merge grammar reaches the window
edge exactly within the corpus's own code — no re-pricing, no parse change,
no bank cost. The v2 freeze proceeds as engineering.

## §5. THE KNOWN ENCODINGS' AUDIT (recursion sub-question 4)

| encoding | C_1/C_0 price | vs the floor | R1 round-trip | R3 w-recovery | verdict |
|---|---|---|---|---|---|
| corpus's own code (the append remake) | 3/5 | AT its class's per-tree floor (unique); Kraft-tight so no in-code improvement exists; 2 bits above the pure 6-atom floor for C_0 | 0 failures / 1348 trees | clean (the fingerprint is IN every carrier; 465142/465142) | the Run-865 baseline: correct per tree, obstructed by the APPEND grammar at the window |
| C1 re-root (negated-var leaves) | 3/3 | above the pure pair floor (2); above the single-value floor (1) | 0 failures / 1348 trees — PASSES R1 | clean | **DIES at Layer L, demonstrated**: the C1-encoded carrier `110110101000001010` is UNDECODABLE under the corpus's parse (f = 0, F-class: the accept anchor P1 dies) — and ¬false re-prices 4 -> 6, the killing's host leaves the window; and the frontier says NO re-root hosts the append form with w-diversity anyway |
| C2 leaf-fold | 0 appended | below every floor — because it is not a pricing scheme | — | **80 violations / 118 per-T checks; fold-blind on the host** (`fold(¬false, w) = ¬false` for ALL FOUR w) | **DIES BY R3**: the zero price is bought by weakening decode-uniqueness — exactly the refuter's killed class |
| C3b node-remake (merge) | unchanged codewords (3/5) — the gain is STRUCTURAL | the floor of its class = 16 exactly (computed, zero slack) | 0 failures / 280 merged cells | clean: 0 violations / 118 | **THE MINIMUM CHANGE**: all four witness values in-window on the host, the banked certification untouched |
| C4 arity change | — | exact zero gain (11/11 checks equal, re-confirmed) | — | — | null candidate; with primitives it is C1-class cost at pair-level-only benefit |

## §6. THE CORRECTION THE FREEZE MUST ABSORB (declared lemmas must be true)

**L6 as stated in the v2 design draft is FALSE at the pure-code level.** Its
text: "within the corpus's language shape, any prefix code prices a
0-witness-bit unit constraint at >= 5 bits", with the proof shape "the three
leaves force >= 2 bits each... every arrangement lands ¬v at 2+3 = 5 or
worse". The exhaustive floor computation refutes this: the 6-atom shape's
floor is **3** (witness: NOT=1, v0=2, Kraft 3/4, remainder deep — a real
tight decode-unique code), and the 8-atom shape's pair floor is **2**. The
proof shape's arithmetic ("three leaves fit only as {2,2,2} or deeper") is
wrong as pure Kraft (the {1,2,3} allocation is feasible for the leaves; what
it gets right is that ALL SIX atoms cannot be short simultaneously — which is
the Kraft-tightness of the corpus's code, not a floor on ¬v_i).

**The corrected L6' (declared here, to replace L6 verbatim BEFORE the freeze):**

> **L6' (the pricing floors)**: (i) Under the corpus's own code — the landed,
> Kraft-TIGHT prefix code (sum = 1 exactly, verified) — a 0-witness-bit unit
> constraint costs 5 bits and a 1-witness-bit costs 3, and NO in-code
> re-pricing exists (the no-free-slot lemma). (ii) Any code pricing a
> 0-witness-bit constraint below 5 re-roots the language: the carrier f
> changes on every string and the entire Layer-E bank voids (demonstrated:
> the C1 carrier is corpus-undecodable; the accept anchor dies). (iii) And no
> re-rooted code (6- or 8-atom shape) hosts the killing's APPEND form with
> full w-diversity inside the window (frontier 19/17 > 16, exact); the joint
> re-root+merge route also fails it (18/15/18/18). The corpus's own code with
> the MERGE grammar is the unique tested route achieving all four witness
> values on the killing's host inside 16 — at exactly 16.

The design pass's CONCLUSION survives — this correction STRENGTHENS the
freeze (C1/C4's rejection now rests on a true lemma and two independent
walls). But a false declared lemma is a falsifier liability: the restart rule
would force a re-registration the moment L6 were exercised. Reword it before
freezing.

## §7. THE SECOND PRE-FREEZE AMENDMENT: THE LENGTH-14 S3 EXPOSURE (caught this pass)

The v2 in-window projection's per-length distinct-carrier counts (exact,
re-derived): **n*=14: 1, n*=15: 4, n*=16: 4.** The design pass's §4/S3
discussion surfaced the 15 and 16 counts but NOT the 14 singleton.

- The length-14 carrier is `11011100010011` — the MERGE of T = ¬¬¬false
  (T_enc = `10101000`) at w = (1,1): five census cells (phi = `10101000` at
  width 8 and its four width-10 padded variants), all mapping to ONE carrier.
- S3's letter: "the emitted family contains >= 2 distinct hardness carriers
  per length." If the yield admits any of those five cells, length 14 emits
  with ONE carrier — the letter fires, and the run lands as Trap B at a
  step that has nothing to do with the mechanism (the letter-vs-mechanism
  failure mode Run 865 itself documented).
- **The amendment (declarable NOW, from string arithmetic alone — the
  exposure cells and their lengths are banked census data, not yield)**:
  extend R'.1 step 3's declared zero-pad lift — currently only n* < 10 pads
  to 10 — to: **for 10 <= n* < 15, pad to 15** (the same banked lift
  mechanism, value-invariant, pad-invariance theorems apply to THIS parse;
  the run verifies the accept anchor live per S1). The family's lengths
  become {15: 5 carriers, 16: 4} — S3-clean by the letter. The alternative
  (leave it, risk the letter firing at 14) buys nothing: the lift is the
  corpus's own certified mechanism applied one step further.

## §8. THE RECURSION'S CLASSIFICATION (each sub-question)

| # | sub-question | classification |
|---|---|---|
| 1 | Per-constraint-type entropy floors (the 0-bit's minimum, the 1-bit's, their mutual distinguishability) | **ANSWERED**: Shannon ~0.97 bits/slot, 1.932 bits joint (census-exact); pure-class floors: single value 1 bit / pair 2 bits (8-atom shape), 3 bits (6-atom shape); corpus-anchored: 3/5 UNIQUE per tree. The 5-bit price is an allocation, not a floor. |
| 2 | The alphabet's constraint (how many syntax elements, their frequencies, the Kraft sum) | **ANSWERED**: all six atoms are mandatory (all occur in the census; frequencies banked); the corpus code is Kraft-TIGHT (sum = 1 exactly) — no free slot, no in-code re-pricing (proved). |
| 3 | The unique-decode condition's price (what decode-UNIQUENESS costs beyond prefix-freeness) | **ANSWERED**: ZERO beyond prefix-freeness for the tree grammar (the parse triggers are the codewords; consumed prefix = enc(T), verified 1348/1348). The price lives in the W-RECOVERY leg: the fold's zero-cost claim is a decode-uniqueness weakening (80/118 injectivity violations, fold-blind on the host) — killed by the frozen R3; the merge recovers w at zero marginal bits (0/118). |
| 4 | The known encodings' audit (the toy's code; the LEAN encoding Run 865 banked; their actual bit costs vs the floor) | **ANSWERED** (§5): the toy's 3/5 is AT its class's floor (unique, Kraft-tight); the lean leaf-remakes' robustness (min-hit 8) is a PADDING-shape datum, not a pricing one; C1 passes R1 but dies at Layer L and the host frontier; the fold dies at R3; the merge is the minimum change at the window edge. |
| 5 | (generated) Does any encoding host the killing's APPEND form with full w-diversity inside 16? | **ANSWERED — NO** (the host frontier theorem, exact: 19/17 > 16 over all re-priced codes; the corpus code gives 20). The append grammar is the binding constraint, not the code. |
| 6 | (generated) Does the corpus-anchored class admit w-diversity inside 16 at all? | **ANSWERED — YES, at the boundary**: the merge grammar, all four w at exactly 16, zero bank cost, zero slack. |
| 7 | (generated) Does the killing TRANSFER to the merged carriers (min-hit on the 280 merge cells)? | **NAMED-OPEN, deliberately unmeasured here** — the registration-first freeze; the v2 run's live min-hit column decides it under the pre-registered fragility-transfer classification (design pass §6/§8, unchanged by this pass). |

## §9. WHAT IT MEANS FOR THE V2 FREEZE

**PROCEED-AS-ENGINEERING.** The information-theoretic floor does NOT exceed
n <= 16: Trap B at the window step is not structural — it was the APPEND
grammar's pricing of the corpus's Kraft-tight code, and the merge grammar
clears the window exactly (all four witness values on the killing's own host
at n* = 16, w-injective, round-trip clean, zero bank cost). The pricing
question is engineering, and the engineering is already priced: C3b is the
minimum change.

Before the draft freezes, two amendments (both declarable now, from banked
string arithmetic alone — no yield data was taken or used):

1. **Replace L6 with L6'** (§6) — the declared lemma must be true; the
   corrected version is STRONGER for the freeze (two independent walls close
   the re-pricing routes: the Layer-L bank-void AND the host frontier).
2. **Extend the declared zero-pad lift to 10 <= n* < 15** (§7) — kills the
   length-14 singleton-carrier S3 exposure before it can fire.

Everything else in the v2 draft (§7 of the design pass: P, s(n), the carrier,
the spec, the census, the bridge, the S1-S4 restatements, the trap mapping
with the fragility-transfer step named) is UNTOUCHED by this pass — the floor
work constrains nothing there, because the floor's verdict is that the
window arithmetic is clearable and always was.

The live boundary is UNCHANGED and now the ONLY one: the fragility transfer
(whether the Q7-tight killing rides the merged padding shapes). The v2 run's
min-hit column on the 280 merged cells decides it, under the pre-registered
classification. If the killing does not transfer, the boundary statement is
the design pass's §8 form — now with the floor work behind it: the window
arithmetic is proven clearable, the fold and re-pricing routes are proven
closed, so the residue would sit ENTIRELY in the fragility-transfer step —
a theorem-shaped handoff either way.

## §10. WHAT WOULD REVERSE THIS

- A checker receipt for a prefix-free, decode-unique code that prices the
  killing's append form at <= 16 for all four witness values (would refute
  the host frontier theorem — the instrument's exactness is the thing to
  attack: the Kraft feasibility device, the branch decompositions, the
  domination bounds are all re-runnable);
- a valid Class-2 decode that is NOT the canonical price per tree (would
  refute the minimality lemma — i.e., a corpus-parse-decodable string
  STRICTLY SHORTER than enc(T) with the same parse tree);
- a merge-grammar carrier at n* < 16 carrying all four witness values with
  the same leaf multiset (would refute the zero-slack claim);
- a corpus result re-pricing the encoding-sensitivity mechanism
  (alpha(n,s)-shaped), per the standing reversal conditions.

## §11. THE DISCIPLINES (checked)

- Python ground truth FIRST: `scripts/wf_t1q1_floor.py` ->
  `scripts/wf_t1q1_floor_out.json`; the instrument verbatim from the banked
  `wf_experiment.py`; the baseline re-derived and matched (1348/1348,
  400/400, 80/80) before any floor was computed.
- The refuter frozen in the instrument's header BEFORE the floor runs (§1).
- NO YIELD MEASUREMENT on any new carrier: no |I|, no min-hit, no P on any
  merged or re-priced carrier — only string/length/Kraft arithmetic and the
  banked receipts (the registration-first freeze holds).
- NO LEAN BUILD. The w-family pad-invariance theorems are cited (§7), not
  rebuilt.
- NO P=NP OR P!=NP CLAIM anywhere: the floor is about the TOY's encoding;
  the filters remain filters.
- TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
- The falsifier (unbundling §7) carried IN FULL, binding; nothing in the v2
  draft's pre-registered structure is weakened — two amendments are proposed
  for declaration BEFORE the freeze, both from banked string arithmetic.
- Circle.
