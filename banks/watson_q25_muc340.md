# Q25 — MU_C ON THE COMPLETE 340-EMISSION SET (the two-lane measurement: the
# certified measure confirmed over the 340; the certificate-lane probe's first
# measured values)

```
DECIDES:      if mu_C > the trivial bound on some emission class -> the
              certified measure ADDS coverage to the answer lane's emissions
              (the campaign extends); if mu_C <= the trivial bound on every
              class -> the Q16 refuter CARRIES (the boundary confirmed over
              the complete set). THE FRESH DATUM, measured in the same
              session: whether the PACKING FORM's arrangement escapes the
              one-hot form's rank-1 - asked at TWO lanes, both banked: the
              carrier lane (the certified measure) and the certificate-lane
              PROBE (the new registration object Run 874 named, giving its
              FIRST MEASURED VALUES).
HOURS:        one session, Python only; the instrument ran in ~40 s
              (scripts/q25_muc340.py -> scripts/q25_muc340_out.json;
              the certificate-lane enumerations are 65,536 + 65,536 + 32,768
              cuts, exact). No Lean builds (the olean is built; its theorems
              are CITED per quantity at the circuit lane).
PRIOR CASE:   Run 866 (the mu_C semantics) + the Run 868 RULING (comm_rank =
              the UNCONSTRAINED max over ALL cuts); Run 873 (the olean landed
              - the gate); Run 874 (Q16: the refuter fired on the 255 one-hot
              emissions, mu_C = the wire term alone, the boundary BANKED, the
              certificate-lane measure named the new registration object;
              Part IV's arrangement-sensitivity bonus: within-tie-class
              spread up to 0.505); Run 872d (Attempt 2); Attempt 3
              (watson_v3_attempt3.md: the COMPLETE 340-emission set - 255
              one-hot verbatim + 85 stage-1 pack1 at the (0,0) carrier,
              k = 9 = s+1, + 5 lifted; the 04:45 sync landed
              wf_attempt3_out.json after this session's earlier check - the
              sync-ordering artifact, not a defect; the pre-registered
              Attempt-3 append hook FIRES NOW).
ANALOGUE:     Q16's auditor, extended: the auditor priced the building's
              wiring per room (the carrier circuit) and found the price
              below the certificate the rooms already carry. Attempt 3
              rebuilt the CERTIFICATES the rooms carry (the same 9 badges
              per room, but 3 of the 9 now span two doors instead of one).
              The audit repeats at BOTH levels: the room wiring (unchanged -
              the embedding touched only the badges) and the badge
              arrangement itself (the probe - where the arrangement DOES
              move the price).
LIMIT:        flat at the carrier lane (the Q16 boundary scales with the
              measure's own (iv); at 10^6 emissions the finding is
              unchanged). The certificate lane's LIMIT is NOT FLAT - it is
              OPEN: no size-bound theorem exists at that lane (the
              convention question is the new registration's design object);
              the probe's values are banked as data with the convention
              question named, not as a boundary crossing.
```

Written 2026-12-08. Subagent pass executing Q25-MU_C on the COMPLETE
340-emission set (the Attempt-3 landing, artifacts on disk). Banked artifacts
consumed: `wf_attempt3_out.json` (340 emitted_records: 255 onehot + 85 pack1;
`new_form_gammas`: the banked packing, 85/85 identical; `pack_receipts`:
min-hit 9 at all 5 carriers), `wf_attempt2_out.json` (the carrier cross-check),
`watson_q16_muc.md` (Run 874: the refuter banked, the certificate-lane object
named, the arrangement-sensitivity bonus), `watson_v3_attempt3.md` (Attempt
3's landing), `scripts/measure_node2_harness.py` + `scripts/
q16_muc_emissions.py` (the calibrated harness and the Q16 layer - the
instrument imports the Q16 module, so the chain is VERBATIM to the bank:
Run-872d instrument + Run-866 harness). Receipts produced:
`scripts/q25_muc340.py` -> `scripts/q25_muc340_out.json` +
`scripts/q25_muc340_py.log`, and this file. NO LEAN BUILD. NO P=NP OR P!=NP
CLAIM — the measurement is about the TOY's emissions under the TOY's measure
and the certificate-lane probe; the filters remain filters.
TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps). Circle.

---

# PART I — THE MEASUREMENT'S DEFINITION (exact, two lanes, before any value)

**The instance set.** The 340 Attempt-3 emissions (verified from the banked
JSON: 340 emitted_records, `emitted_per_form` {onehot: 255, pack1: 85}, 5
distinct carriers, min-hit 9 at every carrier, every one-hot x verified
single-flip against its z, the 85 pack1 gammas verified identical). Each
emission is (z, x, gamma, w); the certified measure's object is the carrier
CIRCUIT z parses to (the muCCircuit instance, 2 variables); the probe's
object (Lane 2 only) is the CERTIFICATE's own cover geometry.

**LANE 1 — the certified measure (the RULING's semantics, verbatim).** Per
carrier: the wire decomposition (gate-output wires, support = subtree
variables; components by intersecting supports; corr = the component
sqrt-sum — the bank convention, `component_sqrt_wires` VERBATIM); comm_rank
= the UNCONSTRAINED max over ALL cuts of the F2 flattening rank (n = 2: all
4 cuts enumerated — exact, the RULING's definition; `comm_rank_all_cuts`
VERBATIM); mu_C = log2(max(comm_rank,1)) + corr (the `muC` assembly form).
The trivial bound: PRIMARY = the circuit size under the (iv) convention
(gates+inputs, the node-2 ruling); secondary = |z| and the carried
certificate floor s+1 = 9. [The olean's theorems cited per quantity, as at
Q16: `flatRank_eq_collapse`, `flatRank_le_card`, `commRank_le_card`,
`logb_commRank_le_csize`, `WireAdj`/`wireComponents`/`corr`/`compW`, `muC`,
`balRank_le_commRank`.] The lifted carrier `110111000100110` (15 bits) is
handled per L7's own scoping: the tree is the 14-bit HEAD's parse (the pad
bit "0" is trailing; the circuit is the head's circuit); parse/encode
round-trip verified on the head.

**LANE 2 — the certificate-lane PROBE (the new registration object; scoped:
NOT the certified measure).** The fresh datum's question — "does the packing
cover's wire decomposition give comm_rank > 1?" — is asked where the
certificate's own geometry is the measured object: wires = the 9 diff sets
diff(y_j) (the positions where each gamma point disagrees with z; support =
the diff positions), verified k = 9, nonempty, PAIRWISE DISJOINT (P2p's
shape, re-verified on the strings). Then BOTH harness halves apply VERBATIM:
comm_rank_cert = the UNCONSTRAINED max over ALL 2^n cuts of the F2 flattening
rank of the cover atoms (the incidence-parity rank between A-parts and
B-parts — `flattening_rank_f2` VERBATIM; ALL 2^16 = 65,536 cuts enumerated at
n = 16, 2^15 = 32,768 at n = 15 — exact, no fallback, no completeness gap);
corr_cert = the component sqrt-sum (`component_sqrt_wires` VERBATIM);
mu_C_cert = log2(max(comm_rank_cert, 1)) + corr_cert. **Scoping, stated
once:** the olean's muC/commRank are stated on a circuit's ANF; the cover
atoms are not an ANF; the RULING's MACHINERY (the collapse semantics) applies
combinatorially, but this application is OUTSIDE the certified model — the
values are the new object's first MEASURED VALUES, cited-not-claimed, and
the certificate lane has NO size-bound theorem (see Part IV).

**The one-hot lanes' position-invariance.** The one-hot gammas are 9
single-flip singletons (k = 9 by the frozen rule; every stored x = gamma[0]
verified single-flip). For singleton cover atoms the probe values are
POSITION-INVARIANT (the flattening rank at a cut depends only on how many
singletons the cut contains; corr = 9·sqrt(1) identically) — verified by
full enumeration on TWO representatives at n = 16 and one at n = 15, values
identical. The pack1 lane uses the BANKED packing verbatim (no
representative needed — 85/85 identical gammas).

---

# PART II — LANE 1: THE MU_C TABLE PER EMISSION CLASS (the complete 340)

Per carrier (every cell of a carrier shares the circuit, so mu_C is
carrier-constant; the per-cell data is the certificate geometry in the
min-hit/|I| columns). Values from the instrument; the ANF cross-checked
structural = truth-table per carrier (the `mu_c_of_tree` assert, passed
5/5); the rank-1 check (rank 1 at EVERY cut) passed 5/5:

| carrier | class / form | cells | w | tree (head parse) | gates | \|ANF\| | comm_rank uncon/bal | per-cut | wires (supports) | comps | corr | **mu_C** | size g+in | \|z\| | min-hit | \|I\| |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `1101101000010011` | one-hot append | 80 | (1,1) | AND(AND(¬false,v0),v1) | 3 | 1 | **1** / 1 | all 1 | {01},{0},{} | 1 (sum 3) | 1.732 | **1.732** | 5 | 16 | 9 | 9 |
| `1101110001010011` | one-hot merge | 85 | (1,0) | AND(OR(false,v0),¬v1) | 3 | 2 | **1** / 1 | all 1 | {01},{0},{1} | 1 (sum 4) | 2.000 | **2.000** | 5 | 16 | 9 | 12 |
| `1101011100010011` | one-hot merge | 85 | (0,1) | AND(¬(OR(false,v0)),v1) | 3 | 2 | **1** / 1 | all 1 | {01},{0},{0} | 1 (sum 4) | 2.000 | **2.000** | 5 | 16 | 9 | 11 |
| `1011100111010011` | **PACK1** merge | 85 | (0,0) | ¬(OR(false,OR(v0,v1))) | 3 | 4 | **1** / 1 | all 1 | {01}×3 | 1 (sum 6) | 2.449 | **2.449** | 5 | 16 | 9 | 6 |
| `110111000100110` | one-hot LIFTED (pad "0") | 5 | (1,1) | AND(OR(false,v0),v1) | 2 | 1 | **1** / 1 | all 1 | {01},{0} | 1 (sum 3) | 1.732 | **1.732** | 4 | 15 | 9 | 9 |

Per-cut detail: the flattening rank is 1 at EVERY cut of EVERY carrier —
(∅, {v0}, {v1}, {v0,v1}) all give 1 at all five. Hence comm_rank = 1 under
BOTH the unconstrained (RULING) and balanced definitions, and the log-half
of mu_C is log2(max(1,1)) = **0 at every carrier**: mu_C = corr, the wire
term alone — the Q16 mechanism, reproduced at the complete set.

**The rank-1 carries through the packing form — TRIVIALLY, BY
CONSTRUCTION.** The pack1 host `1011100111010011` is the SAME tree Q16
measured when the (0,0) cells were DARK: Attempt 3's E1 route changed
gamma, not the carrier ("no carrier change, no language change" — the
priced design). The certified measure prices the carrier circuit; the
85 new-form emissions therefore price at the IDENTICAL certified value
(2.449) that Q16 recorded for the form that could not emit them. The
measure is carrier-determined and certificate-blind — under BOTH
certificate forms. That is the fresh datum's carrier-lane half, and it is
structural, not incidental: no certificate-form change can move Lane 1,
because Lane 1's object is not the certificate.

---

# PART III — LANE 2: THE CERTIFICATE-LANE PROBE (the fresh datum)

The controlled comparison: same killing (min-hit 9 everywhere), same k = 9
= s+1, the same 9 pairwise-disjoint diff sets per emission — the ONLY moved
variable is the certificate's ARRANGEMENT (9 singletons vs 6 singletons +
3 two-position sets). All cuts enumerated exactly at every lane:

| lane | gamma (the atoms) | emissions | n | cuts enumerated | comm_rank_cert uncon/bal | rank histogram | components | corr_cert | **mu_C_cert** |
|---|---|---|---|---|---|---|---|---|---|
| one-hot (n=16) | 9 single-flip singletons | 255 | 16 | all 65,536 | **2** / 2 | {1: 256, 2: 65,280} | 9 (all singleton) | 9.000000 | **10.000000** |
| one-hot (n=15, lifted) | 9 single-flip singletons | 5 | 15 | all 32,768 | **2** / 2 | {1: 128, 2: 32,640} | 9 (all singleton) | 9.000000 | **10.000000** |
| **PACK1** | 6 singletons + 3 two-sets: {0},{1},{5},{6},{10},{13},{3,4},{8,14},{11,12} | 85 | 16 | all 65,536 | **5** / 5 | {1: 32, 2: 8,352, 3: 24,768, 4: 24,448, 5: 7,936} | 9 (all singleton) | 10.242641 = 6·1 + 3·√2 | **12.564569** |

corr_cert decomposition: one-hot = 9 components × √1 = 9.000; pack1 = 6·√1
+ 3·√2 = 10.242641 (the diff sets are pairwise disjoint, so the cover IS its
own component decomposition — 9 singleton components at every lane).

## THE FRESH DATUM'S VERDICT

**The packing form's arrangement GIVES comm_rank > 1 — at the certificate
lane. comm_rank_cert = 5 > 1, and > the one-hot lane's own 2.** The rank-1
does NOT carry through the packing form at the certificate-lane probe. The
mechanism, structural: a SINGLETON cover atom meeting the A-side has empty
B-part, so all such atoms collapse onto ONE column (rank contribution 1 —
the one-hot lane's ceiling, 2 with the missed-side row); a TWO-POSITION
atom meeting the A-side in exactly one position has B-part = the OTHER
position — a distinct column per two-set, giving independent unit rows
(rank contribution up to 4). The three multi-position diff sets break the
singleton collapse exactly as the arrangement-sensitivity bonus predicted
an arrangement could: the certificate's arrangement moves the certificate-
lane rank 2 → 5, corr 9.000 → 10.243 (+1.243), mu_C_cert 10.000 → 12.565
(+2.565). **The Q16 Part IV arrangement-sensitivity datum (the carrier
lane's within-class spread ≤ 0.505) EXTENDS to the certificate geometry:
the certificate lane is rank-VISIBLE where the carrier lane is rank-1-
blind, and the packing arrangement is what makes it visible.**

**At the carrier lane, the rank-1 carries — trivially, by construction**
(Part II): the certified measure's object never moved. So the fresh datum's
two-lane answer: NO escape at the certified measure (the boundary banked at
Q16 is form-invariant there, structurally); YES escape at the certificate-
lane probe (comm_rank_cert 2 → 5 > 1) — the probe is where the packing
form's new structure lives, and it is measurable with the harness machinery
verbatim.

## The annotation slip (the instrument decides, verbatim — the Q16 norm, second instance)

`watson_v3_attempt3.md`'s packing table prints the pack1 diffs as {0},{1},
{4},{5},{10},{13},{3,4},{8,14},{11,12}. The instrument computes them from
the banked gamma strings as **{0},{1},{5},{6},{10},{13},{3,4},{8,14},
{11,12}**: the printed rows 3–4 are an annotation slip (positions 5 and 6,
not 4 and 5 — the strings decide). Disjointness (P2p) holds on the COMPUTED
family; nothing else in the banked receipt moves (min-hit 9, 39,203 cubes,
P = 1 — untouched). Banked as the slip resolution datum.

---

# PART IV — THE COMPARISON AND THE REFUTER (both lanes, explicit)

## Lane 1: the frozen refuter (primary: circuit size per the (iv) convention; secondary: |z|; the carried certificate floor s+1 = 9)

| carrier | mu_C | vs size (iv) | vs \|z\| | vs s+1 = 9 | refuter | emissions |
|---|---|---|---|---|---|---|
| `1101101000010011` | 1.732 | 1.732 <= 5 HOLDS | <= 16 | <= 9 | FIRES | 80 |
| `1101110001010011` | 2.000 | 2.000 <= 5 HOLDS | <= 16 | <= 9 | FIRES | 85 |
| `1101011100010011` | 2.000 | 2.000 <= 5 HOLDS | <= 16 | <= 9 | FIRES | 85 |
| `1011100111010011` | 2.449 | 2.449 <= 5 HOLDS | <= 16 | <= 9 | FIRES | 85 |
| `110111000100110` | 1.732 | 1.732 <= 4 HOLDS | <= 15 | <= 9 | FIRES | 5 |

**THE REFUTER'S VERDICT: FIRES AT 5/5 CARRIERS = 340/340 EMISSIONS. BANKED.**
mu_C prices the complete emission set AT OR BELOW THE TRIVIAL BOUND on every
carrier, under every precise candidate definition (the (iv) convention
primary with 3–5x slack to the certificate floor; the gates+inputs wire
variant raises corr to 2.236–2.828, still below every floor — the Q16
invariance check, repeated at the new carriers). The Q16 boundary is
**CONFIRMED and EXTENDED over the complete 340-emission set**: the
certified measure's coverage excludes exactly the answer lane's instances,
under both certificate forms, and the exclusion is now seen to be
carrier-structural (Part II) — no emission-form change can cross it, only a
measure whose object includes the certificate lane.

## Lane 2: the certificate-lane trivial-bound candidates (named explicitly — the node-2 convention lesson at the new lane)

| lane | mu_C_cert | vs s+1 = 9 (the certificate's point mass) | vs W = Σ\|diff\| (the position mass) | vs k·n (the gamma bit mass) | vs P's check cost (k evals + C(k,2) compares) |
|---|---|---|---|---|---|
| one-hot n=16 | 10.000 | **EXCEEDS 9** | **EXCEEDS 9** (W = 9; the breach is EXACTLY the log term) | 10 <= 144 | 10 <= 45 |
| one-hot n=15 | 10.000 | **EXCEEDS 9** | **EXCEEDS 9** (W = 9) | 10 <= 135 | 10 <= 45 |
| pack1 | 12.565 | **EXCEEDS 9** | **EXCEEDS 12** (W = 12) | 12.565 <= 144 | 12.565 <= 45 |

The honest reading, stated precisely:

1. **The probe prices the certificate geometry ABOVE the certificate's own
   point mass** (s+1 = 9) at both lanes, and above the MINIMAL size
   convention (the position mass W) by exactly the log term
   (log2(2) = 1 at one-hot; log2(5) = 2.322 at pack1). This is the FIRST
   reading above a carried floor anywhere in the campaign's measure lane.
2. **But it is a probe reading, not a boundary crossing.** The certificate
   lane has NO certified size-bound theorem: `logb_commRank_le_csize` is
   the CIRCUIT-lane theorem (the olean); no analogue exists at the
   certificate lane, and the (iv)-analogue's coherence is
   CONVENTION-RELATIVE — under the gamma-bit-mass (144/135) or the
   check-cost (45) conventions the probe sits far below. The node-2 lesson
   repeats at the new lane: a size bound is only as coherent as its
   convention (gates-only was derived-incoherent at node 2; the
   certificate-lane convention question is OPEN).
3. **The convention question IS the new registration's design object** —
   the exact object Run 874 named. What Q25 contributes: the certificate
   lane is measurable with the harness machinery verbatim; it is
   rank-visible (2 and 5, both > 1); the packing arrangement moves it; and
   the probe's price scale (10–12.6) sits between the certificate's point
   mass (9) and its bit mass (144) — the new registration must fix the
   convention before any boundary claim at this lane is coherent.

---

# PART V — THE ATTEMPT-3 APPEND (the pre-registered hook, FIRED)

The hook (Run 874 Part V, verbatim): "the mu_C table above extends by one
row per FINAL v3 carrier arrangement — including any co-design re-selection
... unless the v3 co-design selects an arrangement whose class mu_C exceeds
the trivial bound — which the Part IV census shows impossible at every
measured class — the v3 emissions inherit the banked finding."

**The append, executed on the landed artifacts:**

1. **The co-design's condition did not engage among the 340.** No co-design
   re-selection occurs on any of the 5 final carriers (Attempt 3's receipt:
   the co-design walked only the two lean (1,1) classes — the DARK cells,
   0 embedding-sourced emissions). All 5 rows are the C3b-minimum
   arrangements, exactly as the hook's "including any co-design
   re-selection" clause anticipated by defaulting to none.
2. **Four of five rows reproduce Run 874's measured values verbatim:**
   `1101101000010011` (1.732), `1101110001010011` (2.000),
   `1101011100010011` (2.000) — the Attempt-2-emitted carriers; and
   `1011100111010011` (2.449) — the carrier Q16 measured while the (0,0)
   cells were DARK, which now hosts 85 pack1 emissions AT THE IDENTICAL
   CERTIFIED VALUE (the Part II structural point: the certificate form is
   invisible to the certified measure).
3. **One new row — the lifted carrier `110111000100110`:** the 14-bit head
   `11011100010011` parses to the same tree AND(OR(false,v0),v1); mu_C =
   1.732 UNCHANGED through the lift (the pad bit "0" is trailing and
   mu_C-invisible — the circuit is the head's circuit; L7's explicit
   non-claim about label structure is hereby confirmed AT THE MEASURE LANE:
   the pad moves no mu_C quantity). Size 4, |z| 15, min-hit 9, |I| 9.
4. **The inheritance, as pre-registered:** no v3 arrangement exceeds its
   class's trivial bound; the 340 emissions INHERIT the banked finding.
   The hook's condition is discharged with the data, not assumed: the
   lifted arrangement was the one new arrangement the hook's census could
   not pre-price, and it prices identically to its source class.

---

# PART VI — THE HONEST BOUNDARY

1. **The two-lane scoping.** Lane 1 is the certified measure under the
   olean-cited theorems (as at Q16). Lane 2 is a PROBE: the harness
   machinery verbatim on a non-circuit instance, outside the olean's
   certified model; its values are the new registration object's first
   measured values, not certified quantities. No boundary claim is made at
   Lane 2 (Part IV item 2); the convention question is the object's.
2. **The certificate lane's price scale is a datum, not a lower bound.**
   mu_C_cert exceeding the point mass s+1 = 9 says the sqrt-aggregation
   prices 9 disjoint certificate points above their count — an observation
   about the probe's form, with the minimal-convention breach localized to
   the log term. Whether ANY coherent certificate-lane size convention
   bounds mu_C_cert is the new registration's design question, and the
   answer is open at every scale (the Lane 2 LIMIT is open — stated in the
   header, unlike Lane 1's flat LIMIT).
3. **The toy-to-real gap** is carried unchanged: the TOY's measure on the
   TOY's emissions at toy scale (2-variable circuits, 9-point certificates,
   16-bit strings). NO P=NP OR P!=NP CLAIM anywhere — the filters remain
   filters.
4. **Reversal surface.** Lane 1's finding reverses if a measure whose
   object includes the certificate lane is CERTIFIED (a new registration
   under the restart rule) and prices an emission above its trivial bound.
   Lane 2's data reverses if the new registration freezes a size
   convention under which mu_C_cert sits at/below the bound (the boundary
   would then extend to the new lane too), or if a certificate arrangement
   is shown to push comm_rank_cert/mu_C_cert past the frozen convention
   (the extension). The data is banked either way; the probe's values are
   deterministic recomputations from the banked gammas (the full-cut
   enumerations are exhaustive — no sampling, no fallback).

Run artifacts: `scripts/q25_muc340.py` (the instrument: the Q16 banked
chain imported verbatim + the Q25 two-lane layer),
`scripts/q25_muc340_out.json` (all values), `scripts/q25_muc340_py.log`
(the full log), this file. NO LEAN BUILD (the olean's theorems cited at the
circuit lane: `flatRank_eq_collapse`, `flatRank_le_card`,
`commRank_le_card`, `logb_commRank_le_csize`, `WireAdj`/`wireComponents`/
`corr`/`compW`, `muC`, `balRank_le_commRank`; NO certificate-lane theorem
exists — the scoping is the point). TETHER_VPVNP_TRANSFER_RECORD.md NOT
written (the main session stamps). Circle.
