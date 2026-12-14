# THE S(n,s) MEASUREMENT OVER THE CERTIFIED CELLS

Paper-only probe for the EF-not-p-bounded item (frontier_recon.md:178-185; record :23398; Run 1409 at record :24121).
No builds, no compute, no Lean. Every number below is read from a banked row or is one-line arithmetic on a banked row.
Nothing in `record/TETHER_VPVNP_TRANSFER_RECORD.md` was appended to; no banked file was modified; `gen_status.py` was not run.
P VS NP: OPEN. NO P=NP OR P!=NP CLAIM ANYWHERE. NO LOWER BOUND IS ATTEMPTED OR BANKED.

## 1. WHAT S(n,s) IS, AND WHERE THE FORMULA CAME FROM

**The definition.** S(n,s) is the number of LINES of the Res(k) derivation that converts the record's covering-lemma min-hit argument at a certified cell (n, budget B, k pairwise-disjoint masks, each mask met by the certifier's fixed set S with |S| <= B). The size measure is the field's: "The size of a Res(k) refutation is the number of lines it contains" (Segerlind-Buss-Impagliazzo 2004, quoted at watson_resk_ledger.md:78, :144). Input clauses are a SEPARATE currency: "S(n,s), per-budget form at the cell's own budget B (derivation lines, excluding the instance's input clauses; the instance-inclusive count adds the clause column)" (watson_resk_ledger.md:80).

**The encoding and the rules.** Per cell: y_i ("position i is in S") plus the sequential at-least counter c_{i,t}; the mask clauses C_j = OR_{i in M_j} y_i; the counter families (A)/(B)/(C); the budget axiom unit; the final cut. The derivation rules are U (upward step at a mask position), L (lift), P (pair branch), F (final cut), D (downward, generic form) (watson_resk_ledger.md:47-70). The walk sits in Res(1) = plain resolution, because every line is a clause (1-DNF, term size 1) (watson_resk_ledger.md:109; watson_resk_pairrule.md:97).

**The formula's provenance.** The banked line formula is written out explicitly:

> "Derivation line formula: (non-mask lifts) + (1 + 2*(#singleton masks of rank 2..L)) + (n - d_L lifts) + (pair costs, rule P) + 1 = 2s + n + O(q): Theta(n + s), LINEAR in both." (watson_resk_ledger.md:92)

So O(q) is NOT a constant: it collects the pair costs of rule P (and the counting-convention slack). The pair premium is itself derived: "the premium per pair is O(the number of masks it crosses), which is <= O(k) = O(s + 1); with p pairs the premium is O(p * crossed) subset O(n + s) at these parameters" (watson_resk_pairrule.md:88). The exact per-cell form is the tight one: "S(16,8) = (L + n) + pair premium = (9 + 16) + 20 = 45" (watson_resk_pairrule.md:81), with L = B + 1.

At the abstract scale the record's own ledger is:

> "S = Theta(n*k) instance clauses and O(n^2 + n + k + C(D)*(n+k)) DERIVATION LINES, where C(D) is the instance's interleave-chain count." (record :23422, Run 1058)

**C(D) is the whole content of O(q).** Under the flat encoding the spawn tree re-walks the crossed segment once per interleave chain, and the chain count can be exponential (record :23422; watson_mask_aware.md:39). The mask-aware encoding (MA) moves the mask's membership and rank into the definition, the walk becomes branch-free, and "S = 2k + 2B + 3; at B = k - 1 that is 4k + 1" (record :23424; watson_mask_aware.md:93, :96). C(D) then does not appear.

## 2. THE CELLS AND THE PER-CELL READINGS (never averaged)

Every banked cell with a line reading, from the two full tables: the flat ledger (watson_resk_ledger.md:82-90; the (16,8) row watson_resk_pairrule.md:79-82) and the eight-cell MA re-measure (watson_mask_aware.md:108-117). s := the cell label's second coordinate; B := the budget the derivation actually runs at; L := B + 1; k := the mask count.

| cell | n | s (label) | B | L | k | flat S (banked) | MA plain | MA aliased |
|---|---|---|---|---|---|---|---|---|
| (16,8) | 16 | 8 | 8 | 9 | 9 (6 sgl + 3 pairs) | 45 | 32 | 26 |
| (20,8) | 20 | 8 | 16 | 17 | 17 (15 sgl + 2 pairs) | 44 | 54 | 39 |
| (21,9) | 21 | 9 | 18 | 19 | 19 (18 sgl + 1 pair) | 42 | 59 | 41 |
| (22,8) | 22 | 8 | 17 | 18 | 18 (18 sgl) | 40 | 55 | 37 |
| (23,9) | 23 | 9 | 9 | 10 | 20 (20 sgl) | 33 | 41 | 21 |
| (23,10) | 23 | 10 | 10 | 11 | 20 (20 sgl) | 34 | 43 | 23 |
| (24,9) | 24 | 9 | 9 | 10 | 20 (20 sgl) | 34 | 42 | 22 |
| (24,10) | 24 | 10 | 10 | 11 | 20 (20 sgl) | 36 | 43 | 24 |
| (24, B<=18) generic | 24 | - | 0..18 | 20 | 20 | 81 (ONE derivation, all 19 budgets) | - | - |

Sources: flat rows watson_resk_ledger.md:84-94 and watson_resk_pairrule.md:144; MA rows watson_mask_aware.md:110-117; the generic form watson_resk_ledger.md:94 and record :23436.

**Secondary readings at the same cells (kept, not reconciled).** The kernel-certified emitter re-check banked three flat discrepancies and two MA ones, "exactly Run 1053's convention-ambiguous rows": flat walk 41 vs banked 44 at (20,8); 41 vs 42 at (21,9); 35 vs 36 at (24,10); MA (24,10) plain walk 44 vs banked 43; MA (16,8) plain instance 339 vs certprice 367 (an INSTANCE count, not a line count) (record :23436). These are counting-convention differences of 1 to 3 lines and move no verdict; both readings are recorded here per cell rather than picked.

## 3. THE RESIDUAL, PER CELL

Two conventions, because the record uses the symbol s in two ways: the cell label (as in the (n,s) names and A10's "s-growth axis") and the derivation's budget B (as in the formula "per-budget form at the cell's own budget B", watson_resk_ledger.md:80). The table shows both; no average is taken.

| cell | S | 2s+n (label) | residual | 2B+n (budget) | residual | L+n (tight) | premium |
|---|---|---|---|---|---|---|---|
| (16,8) | 45 | 32 | **+13** | 32 | +13 | 25 | **+20** |
| (20,8) | 44 | 36 | +8 | 52 | -8 | 37 | +7 |
| (21,9) | 42 | 39 | +3 | 57 | -15 | 40 | +2 |
| (22,8) | 40 | 38 | +2 | 56 | -16 | 40 | 0 |
| (23,9) | 33 | 41 | -8 | 41 | -8 | 33 | 0 |
| (23,10) | 34 | 43 | -9 | 43 | -9 | 34 | 0 |
| (24,9) | 34 | 42 | -8 | 42 | -8 | 34 | 0 |
| (24,10) | 36 | 44 | -8 | 44 | -8 | 35 | +1 |

What the residuals say, read per cell:

- **The residual is not one constant and changes sign.** Under the label convention it runs -9 .. +13 (spread 22); under the budget convention -16 .. +13 (spread 29). Both are bounded by a window constant (~16), neither is monotone in n or in s, and neither is small.
- **The tight form is the exact one and its term is one-signed:** S = (L+n) + premium with premium in {0,1,2,7,20} at the eight cells: 0 at six cells, +1 at (24,10), +2 at (21,9), +7 at (20,8), +20 at (16,8) (pair {9,15} interleaved carries +14 of the 20; watson_resk_pairrule.md:81).
- **(16,8) is the window's extreme, not its typical value.** It is the largest flat S (45) at the smallest n, and the only cell where MA plain is cheaper than flat (32 vs 45, delta -13) (watson_mask_aware.md:117, :129). The linear band 33-44 was measured at the seven certified cells BEFORE the (16,8) landing (Run 1050 before Run 1053: record :23406 then :23412); (16,8) extends the band's n-range downward and stays linear, so linearity does not depend on it.
- **The MA residuals are the same story with the opposite sign:** plain +7..+17 on seven cells and -13 at (16,8); aliased cheaper at all eight (record :23424; watson_mask_aware.md:129). The per-cell constant-factor trade is the measured content.
- **No cell forces the conclusion; the pattern is the conclusion:** eight cells, three encodings, two currencies, one growth class - linear.

## 4. IS THE O(q) TERM BOUNDED THE SAME WAY AT EVERY CELL?

**On the eight certified cells: yes, by a window constant, but not by one number.** |premium| <= 20, |residual| <= 16; the term is bounded independent of n and s over the window.

**As a statement about the encoding: no.** O(q) is where C(D)(n+k) lives (record :23422). The record already measured a legal family where C(D) explodes: the ladder M_i = {i, 2k+1-i}, where "the walk to Theta(2^K * K) LINES: 6,087 AT K = 10 AGAINST THE PRICED 600; ~6.3 MILLION AT K = 20 AGAINST 1,600" (record :23422; watson_mask_aware.md:173). At K = 10 the ladder has n = 20 and B = k-1 = 9, i.e. s = 9 <= 10: the same n as the (20,8) cell (whose S is 44) and the same budget as the (23,9)/(24,9) cells (whose S is 33/34), with 6,087 lines in every comparison. No certified cell shares both coordinates, so the honest statement is: at n = 20 the flat walk reads 44 or 6,087 depending on the mask family, and at budget 9 it reads 34 or 6,087. S is therefore NOT a function of (n,s) alone - the mask family enters through C(D), and the flat walk can be two orders of magnitude longer at the same n or the same budget. The MA repair removes C(D) from the formula entirely (4k+1; 41 at k = 10, 81 at k = 20: record :23424), which is why MA, not flat, carries the UNQUALIFIED abstract bound (watson_mask_aware.md:173).

This is the honest boundary the record itself banked: "THE UNQUALIFIED ABSTRACT-SCALE UPPER BOUND VIA THE INHERITED WALK IS REFUSED AS STATED, AND THE HOLE (THE SPAWN TREE) IS NAMED" (record :23422).

## 5. THE PRE-REGISTERED FALSIFIER, PRONG BY PRONG

The falsifier ("the omega dispatch/classical machinery unholdable in Res(k) at any k within s <= 10, or S(n,s) already super-polynomial in s - either fires and the contact re-prices at the theory level") is quoted at record :23398, watson_resk_ledger.md:37, and frontier_recon.md:179-181.

**Prong 1 - the machinery unholdable in Res(k) at s <= 10: NOT FIRED.** Every line of every banked derivation is a clause (term size 1), so the walk sits in Res(1) = plain resolution, hence in Res(k) for every k >= 1 (watson_resk_ledger.md:105-110; watson_resk_pairrule.md:97; watson_mask_aware.md:138). The omega tail is compiled into the instance (counter semantics + one budget axiom unit + one final cut), and the classical injectivity arm is replaced by the counter's prefix semantics over disjoint masks (watson_resk_ledger.md:106-107). Both encodings are now kernel-certified: all 27 traces decide-checked, zero sorryAx (record :23436). No k-bound is consumed anywhere.

**Prong 2 - S already super-polynomial in s (at fixed n): NOT FIRED on the certified cells.** The s-growth readings at fixed n:

| fixed n | reading pair | Delta S / Delta s |
|---|---|---|
| 23 (flat) | 33 -> 34 at B = 9 -> 10 | +1 |
| 24 (flat) | 34 -> 36 at B = 9 -> 10 | +2 |
| 23 (MA plain) | 41 -> 43 | +2 |
| 24 (MA plain) | 42 -> 43 | +1 |
| 23 (MA aliased) | 21 -> 23 | +2 |
| 24 (MA aliased) | 22 -> 24 | +2 |
| 24 (flat, generic) | 81 lines for ALL 19 budgets B = 0..18 | per-budget <= 81, amortized 4.26 |
| ladder k (MA abstract) | 41 at k = 10 -> 81 at k = 20 | +4 per k (4k+1) |

The largest slope is 4 lines per unit of the parameter; the flat per-budget slope is 1-2; the generic form's cost is flat in B. No reading anywhere in the window is super-polynomial in s at fixed n. A10-KR is explicit that the axis above s <= 10 is unmeasured and that no extrapolation is claimed (watson_resk_ledger.md:176).

**The one firing-shaped event, stated honestly:** at the LADDER family (n = 2k, not fixed n) the flat walk IS exponential, 2^K K, at K = 10 (s = 9 <= 10) (record :23422). If prong 2 were read without the fixed-n qualifier, that is a firing - and the record did bank it as an escape and refused the unqualified bound, then repaired it under MA (record :23424). Under MA the ladder is 4k+1 and the event is gone. So the falsifier's verdict is encoding-relative: flat fires at the ladder, MA never does. The certified-cell ledger is flat, and on it the prong does not fire.

## 6. THE n = 10 STRATA CELLS (s = 6..11): CERTIFIED, BUT NO S LEDGER

Runs 1410/1412 completed all six strata at n = 10 (s = 6..11), 72/72 oleans verified (record :24123, :24127; lean/scripts/bank_strata611.jsonl). Those cells are certified SUBSTRATE, and they carry no derivation-line count: bank_strata611.jsonl rows are build telemetry only (Target, ElapsedSec, PeakWsGB, MinFreeGB, KillReason, OleanOk, OleanDetail - 66 rows, e.g. Rung6wChunks1 at 112.4 s / 2.37 GB). No S(n,s) is banked for any n = 10 stratum, so they do not extend the line ledger of section 2.

What they DO carry is a separate currency (kept apart, never blended): the witness/packing ground truth at n = 10 - separated points exactly s+1, nu* = s+1 integral, A sizes 47/52/61/66/73/85 for s = 6..11 (record :23000, :23014; at s = 6 re-derived in Run 1410 as nu* = 7 > 6, A size 47 = ON 34 + OFF 13, the 7 separated points byte-identical to the banked n10_strata.json: record :24123). That point count grows as s+1 - linear, slope 1 - in agreement with the linear class, but it is a WITNESS count, not a Res(k) line count. The ground-truth file itself is `C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata.json` (8,978 bytes, outside the PvNP-Lean corridor): read for this probe, it holds per stratum only the witness verdict ("WITNESS (nu* = s+1 > s)"), the separated points, and the ON/OFF position sets - no derivation-line count. So it confirms the witness reading and contributes nothing to S.

The strata are also the substrate where the size bound fails at every stratum ("WCert mass-only", the record's own residual (i), record :24127), which is a note about the certificate CLASS, not about S.

## 7. THE BANKED READING

**LAW - at the certified cells. NOT an artifact. The pre-registered falsifier did NOT fire as registered (certified population, fixed n).**

- **LAW:** every one of the eight certified cells plus the budget-generic derivation is linear in n and in s (flat 33-45 lines; MA plain 32-59; MA aliased 21-41; generic 81 for all B <= 18; MA abstract 4k+1). The per-cell residual is bounded by a window constant (|r| <= 16, premium <= 20), never averaged, and the slope in s at fixed n is 1 to 4, never more.
- **NOT ARTIFACT:** the linear band was measured at seven cells before (16,8) existed (record :23406 before :23412), and (16,8) is the extreme of the premium, not its source. The (16,8) value does not generalize AS A VALUE (45 is the max), but the form it instantiates does generalize, and MA re-measures the same eight cells linear.
- **FALSIFIER, as registered: NOT FIRED** (section 5). Prong 1 is defeated at k = 1 for all cells; prong 2 is defeated at fixed n by slopes <= 4 and by the flat-in-B generic form.
- **The banked boundary, kept adjacent:** the O(q) term is NOT uniformly bounded. It is C(D)(n+k) plus the pair premium, and C(D) is exponential on the ladder family (6,087 at K = 10) - so S = 2s+n+O(q) is REFUSED as an unqualified law of the flat encoding (record :23422) and holds unqualified only under MA (S = 2k+2B+3, linear on every legal instance, record :23424). The linear-at-10 claim must not be extrapolated above s <= 10 (watson_resk_ledger.md:176).

This changes the frontier item's status in exactly one way and no other: the EF item's cheapest probe has now been run over every banked cell, and the answer is a law of the certified population with a measured, family-dependent correction term - not a proof, not a lower bound, and not a discharge of EF not p-bounded (premise_ef.html:110, :153).

## 8. WHAT I DO NOT KNOW, AND THE CLOSURE SEARCHED

- Whether the abstract minhit conversion (arbitrary mask width, arbitrary disjoint families) is polynomial in general: unmeasured here; the ladder is the one measured escape family and MA is the one measured repair (watson_resk_ledger.md:188; watson_resk_pairrule.md:170).
- Whether the premium stays constant at pair-branch nesting deeper than 2: no such cell is banked (watson_resk_pairrule.md:170); the width-4-without-unit-cuts amendment at (16,8) is the only depth-2 datum (watson_resk_pairrule.md:100-102).
- Why the label s and the budget B disagree at the N20/N21/N22 cells (s = 8/9/8 vs B = 16/18/17): a naming convention in the bank, not a mathematical gap; both residuals are reported in section 3 rather than one being chosen.
- Whether the 1-3 line trace-vs-ledger differences are convention or a counting slip: unresolved and immaterial (record :23436; watson_resk_pairrule.md:171).
- Whether S has any lower bound: unmeasured in both encodings' frames; nothing here reads S as a lower bound (watson_resk_ledger.md:180; watson_mask_aware.md:207).
- Closure searched: the master record rows :23398, :23406, :23412, :23422, :23424, :23436, :24121, :24123, :24127, :23000, :23014; the three banked Res(k) documents (ledger, pairrule, certprice) and watson_mask_aware.md; premise_ef.html; frontier_recon.md. No further source was read, and none is claimed.
