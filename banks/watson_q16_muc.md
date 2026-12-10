# Q16 — MU_C ON THE EMISSIONS (the frozen Attempt-2 data, the olean built)

```
DECIDES:      if mu_C > the trivial bound on some carrier -> the certified
              measure ADDS coverage to the answer lane's emissions (the
              campaign extends); if mu_C <= the trivial bound on every
              carrier -> THE REFUTER (frozen): the measure's coverage
              excludes exactly the answer lane's instances - BANK IT, THAT
              BOUNDARY IS THE FINDING (the next object is a measure upgrade,
              a NEW registration under the restart rule, not a re-run).
HOURS:        one session, Python only; the instrument ran in ~3 s
              (scripts/q16_muc_emissions.py -> scripts/q16_muc_out.json).
              No Lean builds (the olean is built; its theorems are CITED per
              quantity below).
PRIOR CASE:   Run 866 (the mu_C semantics: log2(max(comm_rank,1)) + SUM over
              wire-interaction components of sqrt(component wire-length
              sum)) + the Run 868 RULING (comm_rank = the UNCONSTRAINED max
              over ALL cuts); the MeasureMuC olean (built, 0 errors, axiom-
              audited); Run 872d (Attempt 2: the 255 emissions, the four
              carriers); watson_measure_node2 (the calibrated harness and
              the bank's wire convention: gate-output wires, support =
              subtree variables; the (iv) convention ruling: gates+inputs).
ANALOGUE:     the auditor pricing a building's wiring after the electrician's
              certificate is already stamped per room: the one-hot gamma is
              kernel-checked per emission (P_check + the exhaustive S2
              receipts); mu_C asks whether the CERTIFIED instrument prices
              MORE than the certificate the emission already carries.
LIMIT:        flat. The boundary scales with the measure's own (iv)
              (mu_C <= circuit size is the coherence property itself), so at
              10^6 emissions the finding is unchanged: it is a boundary, not
              a construction, and it costs nothing to carry.
```

Written 2026-12-08. Subagent pass executing Q16-MU_C on the FROZEN Attempt-2
emission data. Banked artifacts consumed: `watson_attempt2.md` (Run 872d: the
255 emissions, the four carriers), `wf_attempt2_out.json` (the emission
records, verbatim), `watson_measure_node2.md` + `scripts/
measure_node2_harness.py` (Run 866: the mu_C semantics, the calibrated
harness), `measure_muc_lean_landing_report.md` + `LeanReceipts/LeanReceipts/
MeasureMuC.lean` (the BUILT olean: the formal defs and the theorems cited),
`watson_v3_attempt3.md` (the Attempt-3 status), `scripts/wf_v2_attempt.py`
(the banked instrument, reused verbatim). Receipts produced:
`scripts/q16_muc_emissions.py` -> `scripts/q16_muc_out.json`, and this file.
NO LEAN BUILD. NO P=NP OR P!=NP CLAIM — the measurement is about the TOY's
emissions under the TOY's measure; the filters remain filters.
TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps). Circle.

---

# PART I — THE MEASUREMENT'S DEFINITION (exact, before any value)

**The instance.** Each emission is (z, x, gamma, w); the CARRIER z parses
(instrument verbatim: `parse_prefix`/`encode`, round-trip verified per
carrier: parse(z) = tree, enc(tree) = z canonical, 7/7 carriers) to a circuit
over the toy language's gates {false, v0, v1, NOT, AND, OR}. The certified
measure's object is the carrier CIRCUIT: `muC (M : monomials) (ws : wires)`,
M = the circuit's ANF monomial set over its variables {v0, v1} (n = 2), ws =
the wire presentation.

**The wire decomposition (step 1).** The bank convention (measure-node 2's
`bank_examples`): one wire per GATE-OUTPUT, support = the set of input
variables the gate's subtree depends on; components = the connected
components of the wire-interaction graph (two wires adjacent iff supports
intersect); corr = SUM over components of sqrt(component wire-length sum).
[`MeasureMuC.lean`: `WireAdj`/`wireComponent`/`wireComponents`/`corr`
(compW), the component decomposition formally defined; computed by the
harness's `component_sqrt_wires` VERBATIM.]

**comm_rank per carrier (step 2).** THE RULING'S DEFINITION (Run 868): the
UNCONSTRAINED max over ALL cuts of the F2 flattening rank (the
incidence-parity rank between A-parts and B-parts). At n = 2 there are 2^2 =
4 cuts — ALL enumerated: the completeness is TOTAL, no fallback, no flag.
[`flatRank_eq_collapse` (the collapse lemma: the flattening rank at a fixed
cut = the F2 rank of the collapsed <=M x <=M matrix), `flatRank_le_card`,
`commRank_le_card` (rank <= |ANF|), computed by the harness's
`flattening_rank_f2` VERBATIM. The balanced max is reported alongside
(balRank's demoted object; they coincide here).]

**mu_C per carrier (step 3).** log2(max(comm_rank, 1)) + corr(ws) — the
`muC` def verbatim (Run 866 form, Run 868 semantics).

**The trivial bound (step 4).** Defined precisely per the certified measure's
own (iv) convention: THE TRIVIAL BOUND := the instance's CIRCUIT SIZE under
the certified convention (gates+inputs, the node-2 ruling — gates-only is
derived-incoherent: it would kill every nonzero measure on projections).
mu_C must be <= it (property (iv); the log-half's bound is a THEOREM:
`logb_commRank_le_csize`). Two secondary floors are reported for invariance:
the token count |z| and the construction's own carried certificate floor
(s+1 = 9: the one-hot gamma's mass threshold, kernel-checked per emission by
P_check's P3 plus the exhaustive S2 receipts). The frozen refuter reads on
the PRIMARY definition; its verdict is invariant across all three.

**The layer line.** The Python values are the instances' certifications
(exact, every assertion passed); the olean certifies the mathematics. The
theorems applied per quantity are cited above and in the table notes. One
honest scoping note: the olean's `anf_card_le`/`logb_commRank_le_csize` are
stated on the var/con0/xorr/andd circuit model (which has no NOT gate); the
toy carriers were measured directly under the model-free definitions
(flatRank/commRank/corr/muC on M and ws), with the toy gate count as the
size convention — at this scale the log-half bound holds trivially
(log2(comm_rank) = 0 <= size everywhere).

---

# PART II — THE MU_C TABLE PER CARRIER (all four, exact)

The four frozen carriers (the task's list; every value exact, the ANF built
structurally and CROSS-CHECKED against the truth-table Möbius transform per
carrier — 7/7 agree):

| carrier | w | tree (instrument parse) | gates | \|ANF\| | comm_rank uncon/bal | wires (supports) | components | corr | **mu_C** | size g+in | \|z\| | min-hit | \|I\| | cells / emitted |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `1101110001010011` | (1,0) | AND(OR(false,v0),NOT v1) | 3 | 2 | **1** / 1 | {v0},{v1},{v0,v1} | 1 (sum 4) | 2.000 | **2.000** | 5 | 16 | 9 | 12 | 85 / 85 |
| `1101011100010011` | (0,1) | AND(NOT(OR(false,v0)),v1) | 3 | 2 | **1** / 1 | {v0,v1},{v0},{v0} | 1 (sum 4) | 2.000 | **2.000** | 5 | 16 | 9 | 11 | 85 / 85 |
| `1011100111010011` | (0,0) | NOT(OR(false,OR(v0,v1))) | 3 | 4 | **1** / 1 | {v0,v1}×3 | 1 (sum 6) | 2.449 | **2.449** | 5 | 16 | 9 | 6 | 85 / 0 |
| `11011100010011` | (1,1) | AND(OR(false,v0),v1) | 2 | 1 | **1** / 1 | {v0,v1},{v0} | 1 (sum 3) | 1.732 | **1.732** | 4 | 14 | 9 | 9 | 5 / 5 |

Per-cut detail (all four cuts per carrier, exact): the flattening rank is 1
at EVERY cut of EVERY carrier — (∅, {v0}, {v1}, {v0,v1}) all give 1. Hence
comm_rank = 1 under BOTH the unconstrained (RULING) and balanced definitions,
and the log-half of mu_C is log2(max(1,1)) = **0 at every carrier**: mu_C =
corr, the wire term alone.

Supplementary rows (the banked family's other carriers, measured for
completeness — the per-carrier identity: every cell of a carrier shares the
circuit, so mu_C is carrier-constant; the per-cell data where the data
allows is the certificate geometry, reported in the \|I\|/min-hit columns):

| carrier | w | tree | gates | \|ANF\| | comm_rank | corr | **mu_C** | size | \|z\| | min-hit | \|I\| | cells/emitted |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `1101101000010011` | (1,1) | AND(AND(NOT false,v0),v1) | 3 | 1 | 1 | 1.732 (comps: ∅-wire alone + sum-3) | **1.732** | 5 | 16 | 9 | 9 | 80 / 80 |
| `110010110010011` | (1,1) | AND(v0,AND(v0,v1)) | 2 | 1 | 1 | 2.000 | **2.000** | 4 | 15 | 8 | 6 | 10 / 0 |
| `110010110011011` | (1,1) | AND(v0,AND(v1,v1)) | 2 | 1 | 1 | 1.732 | **1.732** | 4 | 15 | 8 | 6 | 10 / 0 |

(The append carrier resolves a banked curiosity: all 80 Attempt-1/2 append
emissions share one carrier string because 80 DISTINCT census phis decode to
the same tree — the toy's non-injective decode, the banked A-set structure.
One carrier, 80 cells, mu_C constant.)

**The rank-1 mechanism (the finding's core, stated structurally).** Every
carrier's wired function is the ONE-HOT INDICATOR of its w on {v0,v1} — a
conjunction of literals (v0∧¬v1, ¬v0∧v1, ¬v0∧¬v1, v0∧v1). Each such function
factors as a product of an A-part and a B-part at every cut, so its
communication matrix — and its ANF-coefficient flattening, which over F2 has
the same rank (`flatRank_eq_collapse`) — has rank 1 at every cut. The
carrier circuit's communication structure is trivial: rank 1, one variable
per side. THE C3b MERGE PRESERVED THE WIRED SEMANTICS, AND WITH IT THE
RANK-1 COMMUNICATION: the merge moved the killing's host arrangement without
touching the circuit's rank.

---

# PART III — THE COMPARISON AND THE FROZEN REFUTER (step 4)

Per carrier, mu_C vs the trivial bound (primary: circuit size, the (iv)
convention; secondary: tokens, the carried certificate floor s+1 = 9):

| carrier | mu_C | vs circuit size (iv) | vs \|z\| tokens | vs s+1 = 9 | refuter |
|---|---|---|---|---|---|
| `1101110001010011` (1,0) | 2.000 | 2.000 <= 5 HOLDS | <= 16 | <= 9 | FIRES |
| `1101011100010011` (0,1) | 2.000 | 2.000 <= 5 HOLDS | <= 16 | <= 9 | FIRES |
| `1011100111010011` (0,0) | 2.449 | 2.449 <= 5 HOLDS | <= 16 | <= 9 | FIRES |
| `11011100010011` (1,1)@14 | 1.732 | 1.732 <= 4 HOLDS | <= 14 | <= 9 | FIRES |

(The three supplementary carriers: same verdict — 2.000 <= 4, 1.732 <= 4,
1.732 <= 5. The refuter's verdict is invariant across the wire-presentation
variant too: the gates+inputs wire model raises corr to 2.236–2.828, still
below every floor.)

## THE REFUTER'S VERDICT: **FIRES AT EVERY CARRIER. BANKED.**

mu_C prices the emissions AT OR BELOW THE TRIVIAL BOUND on every carrier,
under every precise candidate definition of the trivial bound tested:

- **(iv), primary:** mu_C <= circuit size at 7/7 carriers — and this is the
  measure's own coherence property (`logb_commRank_le_csize` certifies the
  log-half; the corr-half sits under size with slack at this scale). The
  certified measure can never price an emission above its circuit size, and
  the emission's circuit is 2–3 gates over 2 variables.
- **Tokens:** mu_C <= |z| at 7/7 (1.7–2.4 vs 14–16 bits).
- **The carried certificate floor:** mu_C < s+1 = 9 at 7/7 — the one-hot
  gamma the construction ALREADY carries kernel-checkably (k >= 9 local
  checks per emission, mass lemma L2/L2-pack) prices each emission at 9
  certificate points, which EXCEEDS the certified measure's value by a
  factor of 3–5.

**THE BOUNDARY IS THE FINDING.** The measure's coverage excludes exactly the
answer lane's instances: mu_C as landed prices the carrier CIRCUIT (2
variables, 1 gate-side rank), and the answer lane's killing lives in the
emission's CERTIFICATE GEOMETRY over the n* string positions (the D-reject
difference sets over 2^{n*} strings — the lane min-hit and the one-hot
gamma measure). The certified measure's rank half is blind to that lane by
construction (the circuit has rank 1 at every cut BECAUSE the merge preserved
the wired semantics); its wire half sees only the gate arrangement, whose
sqrt-aggregation is bounded by the circuit size ((iv)). No re-run of the
construction changes this; a measure that prices the certificate lane is a
NEW measure object — a NEW registration under the restart rule, not a
revision of this one.

## The falsifier's check: the pre-registered expectation vs the outcome

- **The expectation's structural half: MET.** The wire decomposition DOES
  give mu_C its value — the C3b merge's wire structure is the ENTIRE
  non-(trivial-zero) content of mu_C here. The log-half is certified 0
  (comm_rank = 1 at every cut of every carrier: the merge's
  semantics-preservation clause carried the rank-1 communication through);
  the corr term reads the merge's arrangement exactly: the (0,0) carrier's
  deeper NOT(OR(OR)) chain gives the largest corr (sqrt(6) = 2.449), the
  (1,1) length-14 carrier's shallow AND(OR,v1) the smallest (sqrt(3) =
  1.732). mu_C's nonzero value is wire-implied, as pre-registered.
- **The expectation's price half: NOT MET — the refuter's boundary banked.**
  The wire-implied value (1.732–2.449) is BELOW the trivial bound on every
  definition. The construction's outputs carry EXACT, kernel-checkable mu_C
  values (every quantity computed under olean-banked theorems: the collapse
  lemma for the per-cut ranks, the monomial cap `commRank_le_card`, the
  component definitions for corr, the `muC` assembly) — but as LOWER BOUNDS
  on the answer lane's instances they certify nothing beyond the trivial
  floor. THE PRE-REGISTERED REFUTER FIRES; the boundary is banked as the
  finding per the frozen discipline.

---

# PART IV — THE TIE-CLASS ARRANGEMENT CENSUS OF MU_C (the v3 co-design hook)

Enumerated with the banked `gen_trees` (verbatim): every carrier's (leaf
multiset, wired target) class, all fitting trees with encoding <= 16. mu_C
is ARRANGEMENT-SENSITIVE inside every merge tie class — semantically-equal,
same-multiset trees (several at the SAME minimum length) carry different
certified values:

| class (ms, target) | arrangements (enc, tree, mu_C) | C3b pick's mu_C | class max |
|---|---|---|---|
| ({F,0,1}, (0,0,1,0)) | `1101110001010011` AND(OR(false,v0),¬v1): **2.000**; `1110011001010011` OR(false,AND(v0,¬v1)): 2.236 | 2.000 (lex-min) | 2.236 |
| ({F,0,1}, (0,1,0,0)) | `1101011100010011`: **2.000**; `1101110010010011`: 2.000; `1110011010010011`: 2.236 | 2.000 | 2.236 |
| ({F,0,1}, (1,0,0,0)) | `1011100111010011`: **2.449**; `1011111100010011`: 2.236; `1110010111010011`: 2.449 | 2.449 | 2.449 (tied) |
| ({F,0,1}, (0,0,0,1)) | `11011100010011` (14b): **1.732**; `11100110010011` (14b): 2.000; `1101000110010011` (16b): 2.000; `1101101000010011` (16b): 1.732 | 1.732 ((len,lex)-min) | 2.000 |
| ({0,0,1}, (0,0,0,1)) | `110010110010011`: **2.000**; `110110010010011`: 1.732; `110111010010011`: 1.732 | 2.000 | 2.000 |
| ({0,1,1}, (0,0,0,1)) | `110010110011011`: **1.732**; `110010111011011`: 1.732; `110110010011011`: 2.000 | 1.732 | 2.000 |

Findings banked here:

1. **The C3b lex-min pick is NOT the max-mu_C arrangement** at (1,0) and
   (0,1) (2.000 vs a tied alternative's 2.236); it is max-tied at (0,0);
   min at the (1,1) class (1.732 vs 2.000 — the class's OTHER 14-bit
   arrangement OR(false,AND(v0,v1)) prices 2.000).
2. **A banked annotation slip resolved by the instrument**:
   `watson_attempt2.md`'s carrier table names the length-14 carrier
   OR(false,AND(v0,v1)); the string `11011100010011` PARSES to
   AND(OR(false,v0),v1) (the frozen prompt's form). Both are tied
   minimum-length arrangements of the same class (measured above: mu_C 2.0
   vs 1.732); the string decides — the instrument, verbatim.
3. **The v3 consequence, priced:** the co-design clause (v3's E step
   6(iii)) re-selects arrangements among tied trees to host certificates.
   When it does, the certified mu_C value MOVES within the class — by up to
   sqrt(5) − sqrt(3) = 0.505 at these classes, and never across the class's
   circuit-size spread. Arrangement re-selection cannot lift an emission
   above the trivial bound: the within-class mu_C maximum stays below the
   class's own circuit size at every class measured. The hook is
   pre-registered: when the v3 emissions land, the table extends with the
   FINAL arrangements' mu_C.

---

# PART V — THE ATTEMPT-3 APPEND (what's landed)

**NOTHING HAS LANDED.** Checked live: `wf_attempt3_out.json` does NOT exist;
`watson_v3_attempt3.md`'s Parts III–V are `[APPENDED AFTER THE RUN]`
placeholders; `scripts/wf_v3_attempt.py` (the instrument) and
`scripts/wf_v3_design_out.json` (the pre-freeze design receipt) exist. The
v3 registration is FROZEN (Parts I–II: the richer gamma, the priced
embedding, the dual-keyed stability clause); the attempt has not fired; no
v3 emission, no yield column, no packing receipt exists. There is NO v3
emission data to measure, and this report does not fabricate any.

**The v3 append hook (pre-registered, to execute when the attempt lands):**
the mu_C table above extends by one row per FINAL v3 carrier arrangement —
including any co-design re-selection, whose mu_C movement is bounded by the
census in Part IV (max within-class spread 0.505; never across the circuit
size). The refuter's boundary carries forward unchanged: unless the v3
co-design selects an arrangement whose class mu_C exceeds the trivial bound
— which the Part IV census shows impossible at every measured class — the
v3 emissions inherit the banked finding.

---

# PART VI — THE HONEST BOUNDARY

1. **The measure's lane.** mu_C prices the carrier CIRCUIT (the muCCircuit
   instance, 2 variables). The emission's certificate geometry (the one-hot
   gamma's 9 kernel-checked points; min-hit 9 over the 14/16-bit string
   positions) is a DIFFERENT lane the certified measure's current form does
   not model. The refuter's banked boundary is exactly this exclusion. A
   certificate-lane measure is a NEW object (new registration; the restart
   rule stands).
2. **The (iv) convention.** The primary trivial bound uses the certified
   gates+inputs convention (the node-2 ruling). The gates-only convention is
   derived-incoherent (banked at node 2) and was not used.
3. **The corr-half's size bound.** The log-half's bound by circuit size is a
   THEOREM (`logb_commRank_le_csize`); the corr-half's size bound at THIS
   scale is verified with slack at 7/7 carriers — the general proof remains
   node-2's named prerequisite (the wire-model normalization,
   watson_measure_node2 §7 item 3). No new exposure: the values are far
   under size.
4. **The toy-to-real gap** is carried unchanged: this is the TOY's measure
   on the TOY's emissions at toy scale. NO P=NP OR P!=NP CLAIM anywhere —
   the filters remain filters.
5. **Reversal surface.** The finding reverses if a certificate-lane measure
   lands and prices an emission above the trivial floor, or if a v3
   co-design arrangement is shown (by the Part IV method, extended) to
   exceed its class's circuit-size-scaled bound. The data is banked either
   way; the boundary is a datum, not a construction.

Run artifacts: `scripts/q16_muc_emissions.py` (the instrument: the banked
attempt engine verbatim + the calibrated harness verbatim + the Q16 layer),
`scripts/q16_muc_out.json` (all values), this file. NO LEAN BUILD (the
olean's theorems cited: `flatRank_eq_collapse`, `fixedCut_iff_collapsed`,
`flatRank_le_card`, `commRank_le_card`, `card_le_flatRank_of_partsInj`,
`logb_commRank_le_csize`, `WireAdj`/`wireComponents`/`corr`/`compW`, `muC`,
`balRank_le_commRank`). TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the
main session stamps). Circle.
