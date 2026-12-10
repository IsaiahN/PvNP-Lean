# THE WITNESS-FORWARD V2 — THE ENCODING DESIGN PASS (the registration DRAFT)

```
DECIDES:     if the C3 node-remake (the merge rule, stability-clause) is the
             minimum pricing change admitting w-diversity inside n <= 16 ->
             freeze this draft as the v2 registration and run it. If the
             merged carriers' live yield shows the killing did not transfer
             (min-hit <= 8 on the merged family) -> the boundary is priced
             (§8): the window arithmetic is clearable, the killing is not
             co-clearable at any tested encoding, and the residue moves to
             the fragility-transfer step, named.
HOURS:       this design pass: one session (the pricing arithmetic banked in
             scripts/wf_v2_pricing_out.json). The v2 run: the Run-865
             cadence (~3 min census + the 280 merge cells' yield columns).
             No builds in this pass.
PRIOR CASE:  runs 807-859 (Q7 cover(A_s)=s+1 TIGHT; Campaign B F-free s<=8
             kernel-certified anticheckers; run 859 growth law, minDNF(16)
             >= 25); Run 865 (the banked first attempt, watson_witness_forward.md
             Part II-III: TRAP B at the window-arithmetic step of the
             emission, S1/S2/S4 clean, the encoding-sensitivity datum).
ANALOGUE:    Fig 10 :276 ("a generator crosses, an instance does not, and the
             level it lands on remakes it") read at the ENCODING level: the
             w-bits do not cross the seam as appended constraints; the level
             (the carrier's own tree) remakes them into structure — the merge
             is that remake priced in bits.
LIMIT:       all arithmetic below is EXACT over the complete banked Run-865
             census (1348 pairs, widths 8 and 10, scripts/wf_v2_pricing.py —
             the banked instrument verbatim). NO YIELD MEASUREMENT on any new
             carrier was taken at the design pass (the registration-first
             freeze: the draft must not see its own killing data before it is
             frozen); every yield column below is marked LIVE (the v2 run
             measures it). NO P=NP OR P!=NP CLAIM — this pass prices the
             EXPERIMENT'S ENCODING; the filters remain filters.
```

Written 2026-12-07. Subagent design pass, executing the BOARD REORDER's
terminal lane: the minimum pricing change admitting w-diversity inside the
certified window, as the v2 registration DRAFT. Banked artifacts consumed:
`watson_witness_forward.md` (Run 865 in full), `watson_halvin_unbundle.md`
(§7 falsifier, IN FULL, binding), `wf_registration.json`,
`scripts/wf_experiment.py`, `wf_attempt1_out.json`. Receipts produced:
`scripts/wf_v2_pricing.py` -> `scripts/wf_v2_pricing_out.json`. This file does
NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO
LEAN BUILD. NO P=NP OR P!=NP CLAIM. Circle.

---

# §0. THE RESIDUE AND THE DESIGN QUESTION

Run 865's named firing step (witness_forward Part III): R.1 step 3, the window
check `10 <= |z_head| <= 16`. The toy's prefix code prices a 1-witness-bit
unit constraint at 3 bits (the var leaf itself) and a 0-witness-bit at 5 bits
(NOT var = '10'+'0xx'). The leaf-remake's length is
`6 + |enc(T)| + |C_{w0}| + |C_{w1}|`; inside 16 bits this admits only
w = (1,1): all four w values cannot pass, the 948 out-of-window cells carry
every w-diverse pair, and the emitted family is one carrier at one witness
value — S3's family clause failed at the WINDOW, not at the mechanism (the
construction-level responsiveness was 465142/465142: the fingerprint is IN
every carrier; it is the FAMILY that is uniform).

THE DESIGN QUESTION: the minimum pricing change admitting w-diversity inside
n <= 16 — under the four constraints: remake-not-carry (the w-bits are
STRUCTURE, never appended carry), the certification-task form (accept iff
x = z, reject iff f(x) != f(z) — unchanged), the Q7-tight cover shape
(unchanged in kind), the falsifier's registration-first discipline.

THE ADMISSIBILITY AXIS (the pass's first finding, and the ranking's spine):
the Run-865 bank has TWO layers with different revision costs.

  - Layer E (the construction): the remake step that builds z_head from
    (T, w). Changing it changes NOTHING downstream of the string: the carrier
    f, the predicate P, s(n), the spec, the census, the window's banked
    certification (Campaign B, run 859), the bridge B1-B3, the lemmas L0/L2 —
    all apply verbatim, because the emitted object is still a string scored
    by the SAME f.
  - Layer L (the language): the prefix code itself (parse/encode). Any change
    here changes which strings decode — i.e. f changes on EVERY string — and
    the entire Layer-E bank (the certified window, the minDNF floors the
    bridge leans on, Q7's tightness measured on the corpus's carrier, Run
    865's own 80 receipts) is VOID: the window would need re-certification on
    a new carrier, unbounded a priori.

So "minimum pricing change" is measured against Layer E. One candidate lives
entirely in Layer E (C3); one lives in Layer E but relocates the residue (C2);
two must breach Layer L (C1, C4) and are priced accordingly. The EXACT Kraft
arithmetic that forces this split is in §2.

---

# §1. THE PRICING BASELINE (exact, re-derived from the banked instrument)

The banked instrument (wf_experiment.py, verbatim): parse/encode with
'00'=false, '010'=var0, '011'=var1, '10'+t = NOT t, '110'+t1+t2 = AND,
'111'+t1+t2 = OR. The banked append remake:
`z_head = '110'+'110'+enc(T)+CENC1[w0]+CENC2[w1]` with
CENC1 = {1:'010', 0:'10010'}, CENC2 = {1:'011', 0:'10011'}.

THE PRICING TABLE (baseline = Run 865's design):

| object | bits | note |
|---|---|---|
| AND node | 3 | '110', one per binary conjunction |
| constraint, witness bit = 1 | 3 | the var leaf ('010'/'011') |
| constraint, witness bit = 0 | 5 | NOT var ('10'+leaf) |
| remake overhead | 6 | two AND nodes |
| total | 6 + \|T\| + \|C_{w0}\| + \|C_{w1}\| = 12 + \|T\| + 2·(zero-bits) |

THE WINDOW BUDGET (n* <= 16), per w: |T| <= 4 for w=(1,1); |T| <= 2 for any
w containing a 0-bit — and the cheapest satisfiable T in the language is 3
bits (a bare var). So NO 0-bit w passes any satisfiable T: the banked
obstruction, re-derived exactly.

THE SAME-BASIS ANCHOR (recomputed this pass, matched against
wf_attempt1_out.json): census 1348/1348; in-window 400/400; out-of-window
948/948; the 80 banked emitted carriers reproduced STRING-EXACTLY (80/80).
Per-w census pairs: (1,1): 481, (1,0): 337, (0,1): 337, (0,0): 193 —
w-diverse (w != (1,1)): 867; the 948 out-of-window = 867 w-diverse + 81
w=(1,1) pairs with |T| >= 5. Out-of-window length distribution 17..26, mass
at 17 (320: the leaf-remakes with one 0-bit) — matches the banked report.

---

# §2. THE FOUR CANDIDATES, PRICED EXACTLY

All numbers from `scripts/wf_v2_pricing_out.json`, computed over the complete
banked census. "Coverage" = in-window census pairs; "w-budget" = distinct w
values with at least one in-window cell; "w-faithful cells" = census pairs
whose carrier CHANGES when w changes (the fingerprint's true budget).

## C1 — a leaner w-bit coding (the constraint codeword's price reduced)

THE KRAFT FLOOR (exact, the pass's load-bearing negative): within the corpus's
language shape (three leaves {false, v0, v1}, one unary operator NOT, two
binary operators), ANY prefix code prices NOT(v_i) at >= 5 bits. Proof shape:
the three leaves force >= 2 bits each (two vars at 1 bit exhaust the alphabet;
Kraft: three leaves fit only as {2,2,2} or deeper), and the NOT prefix plus
two binary operators cannot fit under the leaves' complement in fewer than 2
more bits — every arrangement lands ¬v at 2+3 = 5 (the banked code) or worse.
Reaching 3 requires NEGATED-VAR LEAVES (¬v0, ¬v1 as atoms): and the banked
code has NO free prefix slot for them (every extension point is inside an
existing codeword's prefix: '00' is a complete leaf, '010'/'011' complete,
'10' the NOT prefix, '110'/'111' the binaries). ANY addition re-roots the
whole code — false itself moves off '00' — so ¬false re-prices too.

Concrete instance priced (the Kraft-tight re-root: '000'=false, '001'=v0,
'010'=v1, '011'=(¬v0), '100'=(¬v1), '101'+t=NOT, '110'/'111' binaries;
constraint prices C_1 = 3, C_0 = 3; round-trip over all census trees: 0
failures):

| quantity | value |
|---|---|
| bits-per-constraint | C_1 = 3, C_0 = 3 (was 3/5) |
| window budget | 6 + \|T\|_1 + 6 <= 16 ⟺ \|T\|_1 <= 4 |
| coverage | **800/1348** in-window |
| w-budget | **4/4** — per w: (1,1): 320, (1,0): 200, (0,1): 200, (0,0): 80 |
| THE FATAL FLAW | the ¬false re-prices 4 → 6 bits: **the fragile carrier (the killing's host) leaves the window** (L = 18 for w=(0,0)) — C_0=3 is bought by inflating the very formula that hosts the killing |
| Layer cost | **the parse must change with the encoder**: demonstrated — the C1-encoded carrier `110110101000001010` is UNDECODABLE under the corpus's parse (f = 0, F-class: the accept anchor P1 dies). As a language change, f changes on every string: the certified window, minDNF floors, Q7-tightness, and all 80 Run-865 receipts VOID; re-certification unbounded |

VERDICT: admits the w-diversity arithmetic but (i) loses the killing's host,
(ii) voids the entire bank. NOT the minimum change.

## C2 — the w-bits folded into the carrier's own structure (the leaf-fold)

The fold: replace EVERY var-leaf v_i by the constant false (w_i = 0) or
NOT-false (w_i = 1); false-leaves unchanged; NO constraints appended. The
w-bits ARE the carrier's leaves — structure in the remake's strongest sense.

| quantity | value |
|---|---|
| bits-per-constraint | 0 appended (the constraint codeword is GONE; each folded leaf costs 2 or 4 bits vs the var's 3) |
| window budget | folded \|T\| <= 11 for every census T (census T's have <= 2 leaves): **1348/1348 in-window** — the window arithmetic is fully cleared |
| w-budget | 4/4 formally |
| w-faithful cells | **16/1348** — the fold is w-faithful only on T's containing BOTH vars; single-var T's fold w's other bit into nothing (480+480 cells), var-free T's fold NOTHING (372 cells, incl. all 320 ¬false cells) |
| THE FATAL FLAW | the fragile carrier is FOLD-BLIND: fold(¬false, w) = ¬false = '1000' for ALL FOUR w — the killing's host cannot carry w-diversity under the fold at all; the fold's w-injectivity fails on 80/118 per-T checks; construction-level responsiveness collapses to 152484/465142 (32.8%) |

VERDICT: clears the window and RELOCATES the residue to the fold step — Trap
B's firing step moves from the window arithmetic to the fingerprint loss, and
lands on exactly the cells that host the killing. The priced lesson: THE
WINDOW IS NOT THE ONLY BUDGET — the fingerprint has its own arithmetic, and
the fold spends the window to bankrupt the fingerprint.

## C3 — a different leaf-remake point (the node-remake: the merge rule)

Two sub-cases, priced separately because they are materially different:

**C3a — pure node choice (re-association only).** The append's cost is
3 per binary node plus the conjunct codewords; ANY binary re-association of
the same conjunct list has the same node count. EXACT ZERO GAIN (11/11
checks equal, incl. the pair-as-one-conjunct form). Recorded as the null
candidate: moving the remake point WITHOUT sharing structure re-prices
nothing.

**C3b — the node-remake with NOT-sharing (THE CANDIDATE).** The De Morgan
merge: negated conjuncts that sit side by side in the wired formula
T ∧ (v0=w0) ∧ (v1=w1) can share ONE NOT: ¬A ∧ ¬B = ¬(A ∨ B), each merged
member dropping its private NOT (2 bits) under the shared one, and T's own
NOT-node unfolds into the pool when T is a negation. The w-bits enter as the
LEAF CHOICES inside the shared structure — structure, not appended
constraints; the remake-not-carry law honored at the deepest level (the
constraints do not exist as separate objects at all).

THE DECLARED RULE (exact; this is v2's R.1 step 2'):

  (i) STABILITY: if the banked append form fits the window
      (6 + |T| + |C_{w0}| + |C_{w1}| <= 16), emit the banked append tree
      VERBATIM — the Run-865 carriers and their receipts are preserved
      cell-for-cell.
  (ii) Else emit the MINIMUM-LENGTH canonical tree of the UNCHANGED language
      that is (a) semantically equal to the wired formula
      T ∧ (v0=w0) ∧ (v1=w1), (b) over the SAME leaf multiset as the wired
      formula — the padding shape preserved, no redundancy dropped (this is
      the fragility-host preservation clause: Run 865 priced the redundancy,
      not the semantics, as the killing's host) — ties broken lexicographically
      on the encoding. The enumeration grammar is the fixed finite set of
      trees with that multiset and encoding <= 24 bits (census T's have <= 4
      leaves, so the grammar is a bounded constant: E stays poly-time; 0
      no-form cells occurred).
  (iii) If the minimum also exceeds 16, the cell is OUT-OF-WINDOW and the
      minimum is recorded — the window arithmetic is itself census data.

PRICING (exact):

| quantity | value |
|---|---|
| bits-per-constraint | unchanged codewords (3/5) — the gain is STRUCTURAL: each merged negated conjunct saves 2 bits (its private NOT), each absorbed AND node saves 3, paid +2 per positive wrapped into the pool |
| coverage | **680/1348** in-window = 400 append (stability, all w=(1,1)) + **280 merges** |
| merges decomposed | 255 w-diverse + 25 w=(1,1) (T's whose append exceeds 16 but whose redundancy admits a shorter same-multiset form: ¬¬¬false 20→14, ¬¬v0/¬¬v1 18→15) |
| per-w in-window | (1,1): 425/481, (1,0): 85/337, (0,1): 85/337, (0,0): 85/193 (each 85 = the 80 ¬false cells + the 5 ¬¬¬false cells) |
| w-budget | **4/4** — ALL FOUR witness values in-window |
| coverage of the 867 w-diverse pairs | **255/867** |
| w-injectivity per T | **0 violations / 118 checks** (the declared lemma: distinct w → distinct carrier, census-verified) |
| construction-level responsiveness | **465142/465142** — IDENTICAL to the banked append baseline, same basis |
| per-length distinct carriers (pre-yield projection) | n*=14: 1, n*=15: 4, n*=16: 4 |
| Layer cost | **ZERO**: parse, encode, f, P, s(n), spec, census, window certification, bridge, lemmas — ALL unchanged; one declared rule in E step 2 |

THE WORKED EXAMPLE — the fragile carrier T = ¬false (Run 865's killing host),
all four w (strings verified: exact length, exact wired truth table, full
parse consumption):

| w | rule | z_head | n* | tree |
|---|---|---|---|---|
| (1,1) | stability | `1101101000010011` | 16 | AND(AND(¬false,v0),v1) — **the banked carrier, verbatim** |
| (1,0) | merge | `1101110001010011` | 16 | AND(OR(false,v0),¬v1) |
| (0,1) | merge | `1101011100010011` | 16 | AND(¬(OR(false,v0)),v1) |
| (0,0) | merge | `1011100111010011` | 16 | ¬(OR(false,OR(v0,v1))) |

Four distinct carriers, one per witness value, ALL at the window edge n* = 16
— the Q7-tight signature reproduced in the pricing itself: the window is
exactly sufficient, not slack. The leaf multiset {false, v0, v1} is identical
in all four: the padding shape (Run 865's fragility host) is PRESERVED; what
changes is which leaves sit under the shared NOT — the w-bits as pure
structure.

## C4 — the constraint codeword's arity change

| quantity | value |
|---|---|
| within-language (pair-as-one-conjunct, re-association) | **EXACT ZERO GAIN** — 11/11 checks equal: two conjuncts cost two binary nodes regardless of grouping; the arity of a binary tree is arity-invariant |
| with new pair-primitives (W_{ab} leaves, C_pair = 3) | the C1 re-root cost EXACTLY (new leaves ⇒ no free Kraft slot ⇒ full re-encode ⇒ f changes on every string ⇒ the bank voids), at pair-level-only benefit: identical T-coverage to C1, strictly less granularity |

VERDICT: LAST. The arity change is either arithmetic-nothing or bank-voiding.

---

# §3. THE RANKING (the minimum pricing change admitting w-diversity inside n <= 16)

| rank | candidate | w-budget | coverage | killing's host kept? | banked objects changed | verdict |
|---|---|---|---|---|---|---|
| **1** | **C3b node-remake (merge, stability clause)** | **4/4** | 680/1348 (255/867 w-diverse) | **YES — all four w at n*=16, multiset preserved, the 80 banked carriers verbatim** | **NONE (E step 2 only)** | THE MINIMUM CHANGE: the only candidate that admits w-diversity INSIDE the window WHILE keeping the fragile host, the certified window, and every banked receipt |
| 2 | C2 leaf-fold | 4/4 | 1348/1348 | NO — fold-blind on the host ('1000' for all w); w-faithful on 16/1348 cells | E step 2 only, but the residue RELOCATES to the fold step | clears the window, bankrupts the fingerprint: Trap B re-fires at the new step |
| 3 | C1 re-priced language | 4/4 | 800/1348 | NO — ¬false re-prices 4→6, the host leaves the window; and the encoder-only form is incoherent (the carrier is F-class under the corpus parse) | **the language = f = everything** | voids the bank; loses the host; the Kraft floor (C_0 >= 5 in-shape) is the priced obstruction |
| 4 | C4 arity change | 4/4 (primitives) | = C1 | NO | = C1 | zero gain in-shape; C1-class cost out-of-shape |

THE ONE-LINE OUTCOME: the minimum pricing change admitting w-diversity inside
n <= 16 is **C3b** — zero bits re-priced, one rewrite rule declared, the
window's certification untouched, all four witness values in-window on the
killing's own host. The priced boundary it does NOT clear (§8): whether the
KILLING transfers to the merged forms — a live measurement, pre-registered
below, deliberately NOT taken at the design pass.

---

# §4. THE S1-S4 CLAUSES RESTATED UNDER C3 (each clause: what changes wording, what stays)

**S1 (well-formedness) — stays, one added determinism object.**
f is poly-time computable from the instance description: UNCHANGED (the
carrier f is byte-identical). |z|, |x|, |gamma| <= poly(|phi|): UNCHANGED
(the merged z_head is SHORTER than or equal to the append form's length
class). x in D with f(x) != f(z) checked, not assumed: UNCHANGED (P4). E
deterministic: RESTATED — determinism now includes the declared rule's
tie-break (lexicographic on the encoding) and the append-preference; the
rule's inputs are (T, w) only (phi's padding never enters the carrier — same
as the banked z_head_of), so the re-run hash-stability check carries over
verbatim. ADDED: the enumeration grammar is the bounded constant-size tree
set (encoding <= 24 bits over <= 4 leaves) — E's runtime is poly at toy scale
by construction; the scale generalization (a constructive greedy merge) is
declared open and NOT needed by the toy run.

**S2 (NO-side NP-verifiability, the no-forall-re-expansion clause) — stays
verbatim.** P is UNCHANGED (R.0.1 as banked: the accept anchor re-evaluated,
the one-hot Q7-tight cover re-labeled, the mass threshold k >= s+1 = 9, the
pair witness checked — local checks only, never enumerating certifiers). The
exhaustive budget instrument re-runs per emitted cell (all 39,203
z-containing fixed-sets at n = 16 — the banked budget) and must find min-hit
> 8 wherever P = 1. What is NEW is only the strings P is applied to: the 280
merged carriers. The certificate gamma is derivable from w alone plus the
instance: UNCHANGED (the contrastive directions' w-anchor survives the merge
— the flipped string decodes, or fails to, against the w-wired leaf choices
INSIDE the carrier; the anchors are now the shared-NOT leaf positions rather
than appended constraint codewords — same check, same w-terms).

**S3 (input-dependence, the anti-Trap-B clause) — stays, with the census
receipts UPFRONT.** The letter is unchanged. What the design pass adds is
that the clause's three legs are now partially PRE-PAID at the census level:
(a) per-length carriers: the in-window projection has 4 distinct carriers at
n*=15 and 4 at n*=16 (LIVE: the yield filter decides what actually emits);
(b) the different-w check is RUNNABLE by construction (all four w values
have in-window cells — the Run-865 failure "NOT RUNNABLE" is structurally
impossible under v2); (c) the construction-level responsiveness: 465142/465142
computed AT THE DESIGN PASS, same basis as the banked number — the merge is
w-injective per T (0 violations / 118 checks). The residual LIVE risk is
named, not hidden: if the yield filter (|I| >= 9 AND min-hit >= 9) admits
only w=(1,1) cells, the EMITTED family is w-uniform again — that would be
Trap B at a NEW named step (the fragility-transfer step, §6), not at the
window step.

**S4 (load-bearing, the bridge clause) — stays byte-identical.** B1
(identity: the spec is f_n's own restriction), B2 (the certified embedding,
1x on literal count), B3 (the record's direction at constant 8, downstream of
the banked floor minDNF(16) >= 25): NO WORD CHANGES — the carrier, the spec,
the measure, and the downstream constant are untouched by an encoding change
inside E. The H-steps (H-ENC/H-TRANS/H-UNIF/H-CONSTR) carry over verbatim:
the merged carrier is still a raw string carrying (z, x) with the corpus's
own f_n. Trap C's exposure is unchanged: the merge weakens NOTHING (it is a
semantics-preserving, multiset-preserving rewrite of the same wired
formula — the spec's letter cannot move through it).

---

# §5. THE BANKED RUN-865 RESULTS MARKED FOR RE-CHECK (the same-basis list)

The v2 run re-measures under the IDENTICAL instruments (the same min_hit
exhaustive search, the same P_check, the same brute_cube_search, the same
census) so every comparison to Run 865 is same-basis. Banked values in
brackets.

1. **The 80 banked emissions' carriers: the stability identity.** [z =
   1101101000010011 for all 80] — CHECK: hash-identical under the v2 rule.
   ALREADY VERIFIED AT THE DESIGN PASS (80/80 string-exact): these receipts
   (P = 1, NO side = 1, min-hit 9, 39203 cubes enumerated) carry over
   WITHOUT re-measurement. Their S1/S2/S4 status is INHERITED, not re-run.
2. **The merged carriers' contrastive count |I|.** [banked: 9 = s+1 at the
   append carrier — the Q7-tight signature] — LIVE, per merged emission:
   does the tight cover shape (|I| = 9 exactly) survive the merge?
3. **The merged carriers' min-hit.** [banked: 9 = TIGHT; the robustness
   contrast: 8 at the lean leaf-remakes] — LIVE, per merged emission: THE
   decisive column (the fragility transfer). The encoding-sensitivity datum
   (same semantics, different padding, different killing) is exactly what is
   being re-tested on NEW padding shapes that PRESERVE the redundancy.
4. **The F-free contrastive counts** (R.6(i)'s honesty scope). [banked: 4 at
   the append carrier] — LIVE per merged emission, reported alongside the
   full counts.
5. **The completeness-gap census** (|I| >= 9 iff min-hit >= 9). [banked: 0
   gap cells over the 400 in-window cells] — LIVE over the 680 v2 in-window
   cells: the certificate form's exactness on the enlarged denominator.
6. **The encoder round-trip** (decode(enc(T')) = T'). [banked: 0 failures
   over the census trees] — LIVE over the merged trees specifically (the
   merge introduces OR-under-NOT shapes the append never emitted).
7. **The S3 responsiveness count.** [banked: 465142/465142] — re-run at the
   v2 construction level; the design pass already computed the same number
   (465142/465142) — the re-run is the receipt, not new information.
8. **The zero-yield cells' classification.** [banked: 320 cells, |I| in
   {6,7}, min-hit 8, NO side false — the certificate form AGREED with the NO
   side's falsity] — the banked w=(1,1) zero-yield cells are UNCHANGED
   (stability): no re-check needed; the NEW zero-yield cells (if any) are
   the merged carriers' failures, banked with the fragility-transfer step
   named.
9. **The window arithmetic as census data** (R.6(iv)'s declared pricing).
   [banked: the 5-bit obstacle, only w=(1,1) passes] — REPLACED by the v2
   declared pricing (§2 C3b table, the worked example): the v2 run records
   the per-w length distribution as census data (680/1348, the 255/867
   w-diverse coverage).
10. **NO re-check list item exists for S4**: the bridge's inputs (f, the
    measure, the banked floors) are untouched — the v2 run inherits the
    banked S4 receipt.

---

# §6. THE PRE-REGISTERED FALSIFIER, CARRIED (the unbundling §7, IN FULL, binding)

The falsifier's CONTRACT, SUCCESS conditions S1-S4 (as restated §4), and the
census discipline carry over IN FULL from watson_halvin_unbundle.md §7 —
nothing in them is weakened by the encoding change. The trap taxonomy, with
the v2 encoding's specifics:

**TRAP A (the forall returns) — firing step restated.** P's claimed
equivalence fails the exhaustive census on any emitted instance (some
enumerated certifier of <= 8 literals meets the spec while P = 1, or vice
versa), OR P's correctness requires quantification over objects not
represented in (z, x, gamma, w). v2-specific watch point: the merged
carriers' label structure — if the merge somehow changed which flips are
contrastive (|I| or the one-hot distinctness), P2's local checks catch it
per-cell and the offending cell + certifier are recorded (the antichecker
kill-data discipline: what killed it is data). The banked Run-865 S2
instrument (both directions, exhaustive) runs unchanged.

**TRAP B (oblivious degeneracy) — firing steps restated; TWO named steps
under v2.**
  - B-at-the-rule: the merge rule itself loses the fingerprint (two distinct
    w values mapping to one carrier for some T) — PRE-CLEARED at the design
    pass: 0 violations / 118 per-T injectivity checks, responsiveness
    465142/465142, and the four worked-example carriers are pairwise
    distinct. Banked as a declared lemma with a census receipt.
  - B-at-the-yield (THE LIVE RISK): the yield filter admits only w=(1,1)
    cells (the merged carriers prove satisfiability-robust, min-hit <= 8) —
    the emitted family is w-uniform and the O2P-shaped obliviousness returns,
    NOT at the window step (cleared) and NOT at the rule step (cleared) but
    at THE FRAGILITY-TRANSFER STEP. The firing step is named in advance so
    the classification cannot be mistaken for a surprise: the encoding
    bought w-diversity inside the window and the killing did not ride along.
    Banked as Trap B at the fragility-transfer step, with the failing cells'
    min-hit values as the kill-data — OR, if zero cells emit at all, as the
    zero-yield classification below (NOT a trap: yield data).

**TRAP C (the polarity cheat) — unchanged; exposure unchanged.** S4 fails —
the emitted "NO instance" is of a bespoke problem whose spec was weakened
until single-point checkable. v2 has NO new exposure: the merge is a
semantics-preserving, multiset-preserving rewrite inside E; the spec, the
carrier, the measure, and the bridge are byte-identical to the banked
registration. A v2 run that passes S1-S3 but fails only S4 would be a NEW
category error (no mechanism for it is visible in the design) — it would be
banked as Trap C per the letter, with the failing bridge step named.

**The zero-yield classification (pre-registered, extends R.4's clause).**
If NO cell emits across the complete v2 in-window census (680 cells): banked
as the measured yield data with the firing step named — THE
FRAGILITY-TRANSFER STEP (the merged carriers are f-robust: the killing is a
function of the padding REDUNDANCY'S ARRANGEMENT, not its presence) —
classified against the traps with the reason stated: this is NOT Trap A (S2
would still be checked both directions on whatever the census shows), NOT
Trap C (S4 is untouched), and it is Trap B ONLY if some w=(1,1) cells still
emit while no 0-bit w does (a w-asymmetric yield); a fully empty yield is
the honest boundary datum of §8, priced by the run itself.

**The restart rule (unbundling §7, unchanged):** anything declared after
seeing a failing v2 census is void; the run restarts with a NEW registration.

---

# §7. THE V2 REGISTRATION DRAFT (the full form, ready to freeze)

Everything in this §7 is declared BEFORE the v2 attempt runs. The v2 attempt
may execute only after this draft is frozen as the registration (banked as
`wf_registration_v2.json` by the v2 run's Phase 0, verbatim from this §7).
No declaration here may be revised after the v2 census is seen.

## R'.0 The five declared objects — ALL INHERITED except the construction

- **P**: R.0.1 of watson_witness_forward.md, VERBATIM (the local checks; the
  one-hot Q7-tight cover through the remake; the mass threshold k >= s+1 =
  9; never enumerates certifiers). UNCHANGED.
- **s(n) = 8**, fixed, window **[10, 16]**: UNCHANGED (Campaign B's certified
  window; the declared measure remains the cube literal count).
- **The carrier f**: the corpus's own padded-SAT f_n (decodable & decode
  satisfiable; F-class 0), the SAME parse (R.2's code, unchanged): UNCHANGED.
- **The concrete certification task spec**: the falsifier's exact form
  (accept iff input = z; reject iff f(input) != f(z); D = {z} ∪ f_n^{-1}(0);
  lemmas L0/L2 as banked): UNCHANGED.
- **The toy census**: ALL (phi, w), phi width 8 and 10, w in W(decode(phi)):
  UNCHANGED (1348 pairs; the banked A-set overlap 27/27 stands).
- **The S4 bridge** B1/B2/B3 with the H-steps: UNCHANGED, byte-identical.

## R'.1 The construction E — v2 (the ONLY changed object)

E(phi, w), deterministic:
1. T := decode(phi). If phi is not decodable, T is not a formula, or
   T(w) != 1: ABORT (out of contract — no result recorded). [unchanged]
2. **THE REMAKE (v2 — the node-remake under the declared C3b rule):**
   the wired formula is T ∧ (v0 = w0) ∧ (v1 = w1). E emits:
   - (STABILITY) if 6 + |enc(T)| + |C_{w0}| + |C_{w1}| <= 16: the banked
     append form z_head = '110'+'110'+enc(T)+C_{w0}+C_{w1} (the Run-865
     carrier, verbatim);
   - (MERGE) else: the minimum-length canonical tree of the UNCHANGED
     language that (a) is semantically equal to the wired formula, (b) has
     the SAME leaf multiset as the wired formula (the padding shape
     preserved — no redundancy dropped), ties broken lexicographically on
     the encoding; the enumeration grammar is the fixed finite set of trees
     with that multiset and encoding <= 24 bits (a bounded constant at the
     toy window — census T's have <= 4 leaves; E's enumeration cost is
     O(1)-bounded, hence poly-time);
   - (OUT) if the minimum also exceeds 16: emit nothing; the cell is
     recorded with both the append length and the minimum (the window
     arithmetic is census data).
   E does NOT carry phi across unmodified and does NOT append the w-bits as
   constraints in the MERGE branch: the w-bits are the leaf choices inside
   the shared structure (remake-not-carry, Fig 10 :276, at the encoding
   level). Any carry-shaped emission is pre-classified Trap-A-bound.
3. THE WINDOW: n* := |z_head|. If n* < 10: lift by zero-padding to 10 (the
   corpus's OWN certified lift mechanism — value-invariant, KILLS-verified,
   Campaign B; the pad-invariance theorems are for THIS parse: unchanged).
   If n* > 16: OUT OF THE REGISTERED WINDOW — E emits nothing; the cell is
   recorded. [unchanged]
4-7. The carrier table, the contrastive directions (with their w-anchors in
   the carrier's own leaf structure), the emission at |I| >= s+1 = 9 with
   x := z XOR e_{i_1} and gamma := the first 9 one-hot points, and the hash
   of the emission: ALL UNCHANGED from R.1 steps 4-7.

## R'.2 The declared lemmas (NEW, census-receipted at the design pass)

- **L3 (w-injectivity)**: for every census T and distinct w1, w2 in W(T),
  the v2 rule emits distinct carrier strings — 0 violations / 118 checks
  (receipt: wf_v2_pricing_out.json C3_merge.w_injectivity).
- **L4 (responsiveness preservation)**: the v2 construction-level
  responsiveness equals the banked append baseline: 465142/465142.
- **L5 (the stability identity)**: the 80 banked emissions' carriers are
  reproduced string-exactly under the v2 rule (80/80) — their Run-865 S1/S2
  receipts are inherited, not re-measured.
- **L6 (the Kraft floor)**: within the corpus's language shape, any prefix
  code prices a 0-witness-bit unit constraint at >= 5 bits; reaching 3
  requires negated-var leaves, which have no free slot in the banked code —
  any such candidate re-roots the language and voids the bank (the priced
  rejection of C1/C4, §2).

## R'.3 The declared success/trap mapping — §6 verbatim

S2-failure -> Trap A; S3-failure -> Trap B (at the named step: B-at-the-rule
[pre-cleared by L3/L4] or B-at-the-yield [the live risk]); S4-failure ->
Trap C; zero emissions -> the zero-yield classification (the
fragility-transfer step named, NOT a trap unless w-asymmetric); SUCCESS iff
S1-S4 all hold on the emitted family, checked exhaustively.

## R'.4 Declared honesty scopes (extends R.6)

(i) The F-free contrastive counts are reported per merged emission alongside
the full counts (R.6(i) unchanged). (ii) The toy-to-real gap (the per-point
label check is poly only because the toy's formula layer is 2-variable) is
unchanged and carried. (iii) The emitted NO instances still witness the
constant 8, downstream-consistent with minDNF(16) >= 25: unchanged. (iv)
**The v2 window arithmetic (REPLACES R.6(iv))**: the declared per-w in-window
budget is (1,1): 425/481, (1,0): 85/337, (0,1): 85/337, (0,0): 85/193 —
680/1348 cells, 255/867 of the w-diverse pairs, ALL FOUR witness values
in-window on the fragile host at n* = 16 exactly; the out-of-window
remainder is 668 cells whose minimum same-multiset form exceeds 16. (v) NEW:
**the yield columns of the merged carriers were NOT measured at the design
pass** (the registration-first freeze); the v2 run measures them live, and
no v2 design decision may be revised after they are seen (the restart rule).

## R'.5 The v2 run's bank list

`wf_registration_v2.json` (Phase 0, frozen first, verbatim from this §7),
`wf_attempt2_out.json`, `wf_attempt2_py.log`. The v2 implementation extends
`scripts/wf_experiment.py` by the declared rule (the pricing engine is
already banked as `scripts/wf_v2_pricing.py` / `..._out.json`); the yield
instruments are the banked ones, unchanged.

---

# §8. THE HONEST BOUNDARY (priced exactly)

The window arithmetic is CLEARED at the design pass: four witness values fit
inside n <= 16 under C3b, on the killing's own host, with zero bank cost —
that result is EXACT (string arithmetic over the complete census, receipts
banked).

What the design pass CANNOT clear, and prices as the live boundary: **the
fragility transfer**. Run 865's positive bank says the killing is a function
of the PADDING SHAPE (the redundant ¬false arrangement is f-fragile, min-hit
9, TIGHT; the lean arrangements are robust, min-hit 8). The merged carriers
are NEW padding arrangements that PRESERVE the redundancy's multiset but
CHANGE its tree shape. If the killing tracks the multiset, the 280 merged
cells inherit it and v2 lands S1-S4 with a four-witness family — the
composition's residue is closed inside the certified window. If the killing
tracks the finer tree shape, the merged cells are robust, the yield filter
admits only w=(1,1) cells, and the boundary statement is:

> Inside the certified window (n <= 16, s <= 8), every tested encoding
> admits EITHER w-diversity OR the Q7-tight killing, not both: the append
> encoding kills but is w-uniform (Run 865); the fold encoding is w-faithful
> but kills nothing and is blind on the fragile host; the re-priced language
> kills nothing on the host and voids the certified bank; the merge encoding
> is w-faithful on the host and its killing is a live measurement. The
> binding constraint is the fragility-transfer step — the encoding
> sensitivity Run 865 banked is the SAME mechanism that gates w-diversity,
> read from the other side.

That statement is HANDOFF-GRADE either way: the v2 run's min-hit column on
the 280 merged cells decides it, under the pre-registered zero-yield/Trap-B
classification of §6 — no post-hoc redefinition is possible.

The reversal conditions (unbundling §7, unchanged in kind): a checker
receipt for a w-diverse witness-forward family passing S1-S4 inside the
certified window (v2's success form), or a corpus result re-pricing the
encoding-sensitivity mechanism (alpha(n,s)-shaped: the F-free-reach
pattern).

---

# §9. THE DISCIPLINES (checked)

- Python ground truth FIRST: `scripts/wf_v2_pricing.py` ->
  `scripts/wf_v2_pricing_out.json`; the instrument copied VERBATIM from the
  banked `wf_experiment.py`; the baseline re-derived and matched against
  `wf_attempt1_out.json` (1348/1348 census, 400/400 in-window, 948/948
  out-of-window, 80/80 emitted carriers string-exact) before any candidate
  was priced.
- NO YIELD MEASUREMENT on any new carrier at the design pass (the
  registration-first freeze; enforced in the script's design: only
  length/window/string arithmetic was computed). The worked-example
  verification (§2 C3b) checked LENGTH, PARSE CONSUMPTION, and the WIRED
  TRUTH TABLE — never f, never |I|, never min-hit.
- NO LEAN BUILD. The w-family Lean thread (WFamilyDefs/PadSlot/Coverage) is
  the corpus's separate induction; its banked pad-invariance theorems apply
  to THIS parse unchanged and are cited, not rebuilt.
- NO P=NP OR P!=NP CLAIM anywhere: this pass prices the EXPERIMENT'S
  ENCODING inside the toy window; the filters remain filters.
- TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
- The falsifier (unbundling §7) is carried IN FULL, binding; the traps'
  firing steps are restated with the v2 encoding's specifics (§6); the
  restart rule stands.
- Circle.
