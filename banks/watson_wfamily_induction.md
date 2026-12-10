# WATSON DESIGN — THE WINDOW-FAMILY INDUCTION (the terminal item)

(WATSON recursive-design pass, 2026-12-07. The per-(n,s) formal object — the apex's
staged residual (i), the census-generator mint's sibling. Companion artifacts:
`LeanReceipts/LeanReceipts/WFamilyDefs.lean` (the SKELETON, landed — olean 522,032 bytes),
`scripts/wfam_census.py` + `scripts/wfam_census_out.json` (the census),
`watson_wfamily_report.md` (the report). NO P=NP or P!=NP claim is made anywhere —
this stages what is stageable today on the landed modules and names exactly what the
corpus's verdicts will fill.)

---

## THE FIVE-LINE HEADER

- **DECIDES**: the skeleton's landing decides the induction's step SHAPE — the
  certificate-lift route (the load bound b and the total W carry STRUCTURALLY; the
  value partition carries through ONE named slot) is PROVED
  (`wcert_pad_step`/`kills_pad_step`/`cert_spine`/`kills_spine`, all
  `[propext, Quot.sound]`, zero decides). If the corpus's verdicts fill the slots,
  the (n,s)-grid ∀-form becomes an instance composition; if a slot's fill FAILS (a
  Q-refutation), the covered grid shrinks along that spine and the failure is banked.
  Either outcome changes the act (instantiate vs prune), so the pass carried value.
- **HOURS**: one pass — census 40 min (the DP engine reused from Q-L1), the defs
  module ~2.5 h across 6 compile iterations (logs `wfam_defs1..6.log`), docs 40 min.
  Held apart from what it tells us: the artifact is a STAGED skeleton — it proves the
  step's shape, not the corpus's verdicts.
- **PRIOR CASE**: the census-generator mint `B5QCensusGen` (the recursive def + the
  structural invariants, zero decides — the mint's shape is this skeleton's template);
  `ApexPacking` (the hypothesis-complete PackingCert/WCert pattern — the step bundle's
  shape); Q-L1's measured sweep (the lift's ground truth n′=9..20, all-kill); Q11's
  width-flip obstruction (the slot's refuter, now MEASURED at the corpus's own bases).
  Prior ruling staging the (n,s)-grid induction itself: none found in the record — the
  apex ruling binds `Stratum1Step` as a TERM; this pass stages its first PROVABLE layer.
- **ANALOGUE**: the assembly line's gauge-carrier. Each station (the n-rung) stamps
  the unit with the SAME gauge as the previous station's output: the load bound b and
  the total W are carried unchanged (PROVED — structural); the value slot is the paint
  that must survive each trip (NAMED — Q11 names the batch where the paint flakes: the
  F-class points). The landed certified cells are the QA stations where the corpus
  measured the same gauge independently. Living system: relations map (station→unit→
  gauge→trip→QA), not looks.
- **LIMIT**: per-cell cost is constant — the scan's DP ≤ 2^|OFF| states, the Lean step
  is structural (the proofs do not grow with n or s); at 10^6 grid cells the structure
  is unchanged (the def is per-cell, the proofs are per-spine). The skeleton proves the
  certificate side only; the coverage-form windows are a second IH family, staged
  named-not-instantiated. Nothing crosses to the Boolean.

---

## THE CENSUS FIRST (the (n,s) grid's shape from the landed data)

`scripts/wfam_census.py` (ground truth FIRST, before the Lean skeleton compiled; out:
`scripts/wfam_census_out.json`):

| check | outcome |
|---|---|
| 0. label guard | **CLEAN** — every transcribed base point's toy value equals the kernel-checked label (the census transcription-bug lesson: the decoder is the independent check) |
| 1. the B5Q cells' packing form | **NONE of the four is a WCert root**: 6s2 (3 ON/3 OFF, M_raw=2, 2·2 ≥ 3), 6s3 (3·2 ≥ 3), 8s2 (10 ON/6 OFF, M_raw=7, 2·7 ≥ 10), 8s3 (3·7 ≥ 10) — their certified ∀-form is the COVERAGE form (the row-algebra's OR-closure), a separate IH family |
| 1b. the ladder strata | **ALL FOUR are packing roots** (M_raw=1, mass s·1 < s+1): A5w (s=2), A6w (s=3), A7w (s=4), Cert5w (s=5) — re-verified exact |
| 2. the value slot at the bases | the n=6 bases: holds at ALL d = 1..12; the n=8 B5Q bases: **FAILS at every d ≥ 1** — the flip point is `p8 = 10101001`, the shared OFF *probe*: a FAILED decode at width 8 that COMPLETES to satisfiable at width 9 — the Q11 width-flip mechanism, measured at the corpus's own cell |
| 3. the spines (R2a) | the 4 ladder roots × depths 1..10: **all-kill, R2a QUIET** — no scan-failure-with-slot-holding (which would have refuted the Lean chain theorem) — the artifact's Python-side truth verified |
| 4. the embedding | **pad²(cert6s2) = cert8s2's first five points, labels consistent** — the corpus's n=6→n=8 accretion IS the padding descent's embedding (the D0 provenance class) |
| 5. grid context | q2_grid_out.json (grid/n8/scans); liftchain_L1_out.json: 48 sweep cells, all-kills |

**The census's arbitration**: the induction's base set is TWO families — the
*packing-form spines* rooted at the ladder strata (Lean-landed, b=1), and the
*coverage-form windows* (the B5Q cells, whose row-algebra ∀-form awaits Q2's report).
The padding descent is REAL in the corpus's own data (the embedding), and its value
slot is REAL both ways (true at the roots and the n=6 pair; refuted at the F-poisoned
probe point of the n=8 pair).

---

## THE INDUCTION'S STATEMENT'S SHAPE (what `WFamilyDefs.lean` stages)

**The generator** (the mint's shape at the family level):

```
padPt p = p ++ [false]                    -- the point's one-step padding
padFam pts = pts.map padPt                -- the family's step
padFamD 0 pts = pts                       -- the descent's iterate
padFamD (d+1) pts = padFam (padFamD d pts)
genWindow base d = padFamD d base         -- THE (n₀+d, s) cell's datum:
                                          -- the s-spine rooted at the
                                          -- certified (n₀, s) base cell
```

Nothing is transcribed: the bases stay owned by their landed modules (the census's
arbitration names them). The (n,s) reading: `genWindow` at depth d covers the cell
(n₀+d, s) of the spine whose root is the corpus's certified (n₀, s) cell.

**The carried bundle** (`WCertAt d on off wts n b` — the IH's formal content): at
depth d the datum is width-uniform at n+d, the value partition holds, every
OFF-avoiding width-(n+d) term carries load ≤ b (the SAME b), and the total is the
SAME W.

**The step** (`wcert_pad_step`, PROVED — hypothesis-complete in exactly ONE slot):
the bundle carries from depth d to d+1 given only
`hslot : ∀ p ∈ on ++ off, satOfBits (padPt p) = satOfBits p` — the one-step value
partition's preservation. Everything else is structural: the widths (map-append
arithmetic), the load bound (the tail-dichotomy: a width-(n+1) term either refuses
the appended false — then its load is ZERO — or covers it — then its restriction
inherits the base scan via `termSat_pad_split` + the foldl pointwise carry), and W
(`wtSumG_padFam`). `kills_pad_step` composes the kit's `kills` — the padded datum
kills every s-term DNF at width n+1.

**The term-lift's correspondence** (the certificate side, UNCONDITIONAL):
`termSat_lift_any` / `dnfVal_lift` / `correct_liftDNF` — the any-lifted DNF's value
on a padded point equals the original DNF's value on the original point. This is
Q-L1's measured identity and the Q-L3 probe's termSat-half — landed here.

**The induction** (`cert_spine`, PROVED): the bundle holds at every depth —
THE BASE = the corpus's certified cell; THE IH = the bundle at d; THE STEP =
`wcert_pad_step` at the depth-d datum with the slot's depth-d instance.

**The ∀-form** (`kills_spine`, PROVED — the induction's conclusion): for the spine
rooted at a certified base cell (n₀, s) with the corpus's value slot, EVERY depth d
carries the kill — the cell (n₀+d, s) is covered. The covered grid = the union of
the spines rooted at the corpus's WCert cells.

---

## THE IH'S DEPENDENCY (named, not assumed)

The induction consumes exactly TWO corpus-content slots; both are NAMED in the
module and neither is assumed:

1. **THE BASE SLOT** — which certified cells are WCert-shaped. The census's
   arbitration: the ladder strata A5w/A6w/A7w/Cert5w (b=1, mass s·1 < W) are the
   roots; the four B5Q windows (6s2/6s3/8s3/8s2) are NOT packing roots (M_raw 2 and
   7) — they are the coverage-form family, a second IH family whose shape awaits
   Q2's report. The instances (importing the landed Rung2wDefs..Rung5wDefs
   onPts/offPts/onWts + the Assembly load-scans) are the next rung.
2. **THE VALUE SLOT** (`PadSlotAll`, defined in the module with its full provenance
   in the docstring): `satOfBits (p ++ zeros (d+1)) = satOfBits (p ++ zeros d)` at
   every depth. Q-L1 MEASURED it true for the packing roots (d = 1..12, all-kill);
   Q-L3's thread (Q5LiftProbe, in flight on its own thread) proves it for the
   successful-decode class — the failed-decode class is exactly where it FAILS
   (parseLenF's completion hazard); Q11's width-flip obstruction REFUTES it for
   F-poisoned sources, and the census measured the B5Q n=8 bases failing at every
   d ≥ 1 (the flip point: p8, the failed-decode probe).

---

## THE REFUTERS (pre-registered in the census script; outcomes measured)

- **R1** (the base slot empty — no landed WCert-shaped cell): did NOT fire. The
  roots exist and are Lean-landed.
- **R2a** (a scan failure at a spine depth WITH the slot holding — would refute the
  Lean chain theorem itself): QUIET at all 4 roots × depths 1..10. The Lean
  artifact's Python-side truth is verified.
- **R2c** (the embedding/label drift — the corpus's n=6→n=8 transition is not the
  padding descent): did NOT fire — the embedding holds with consistent labels.
- **R3** (the IH-shape refuter — the ∀-form cannot be uniform along a spine):
  FIRED AS DESIGNED at the F-poisoned bases: the value slot fails at the B5Q n=8
  windows (the p8 flip). The honest scoping is vindicated — the slot is named, and
  the failure is banked: the n=8 B5Q cells cannot seed packing spines; they are
  coverage-form cells.

---

## WHAT THE CORPUS'S VERDICTS FILL / WHAT REMAINS

See `watson_wfamily_report.md` (the report): the skeleton stages the defs + the
statement's shape + the PROVED step; the corpus fills the base instances (Q2's
report + the landed strata), the value-slot instances (Q-L3's landing), and the
coverage-form IH family's shape; what remains is the bases module, the coverage
family, and the Q-L3 decode-side substrate.

NO P=NP OR P!=NP CLAIM. Filters are never verdicts; the kernel is the arbiter. Circle.
