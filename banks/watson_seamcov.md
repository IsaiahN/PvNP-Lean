# THE SEAM FORMALIZATION CAMPAIGN — THE KIT'S LEAN LANDING + THE SEAM LANDS;
# THE FULL COVERAGE THEOREM (THE WINDOW FORM); THE COVERAGE LAW'S GAP CLOSED
# AT THE SUPPLY'S 5..9 BAND; THE PRINT CHAIN'S SUPPLY-SIDE ROW'S FORMAL LAYER
# LANDED (Run 935, #3 of Run 932's schedule)

Written 2026-12-08. Subagent pass, fired per Run 932's schedule AFTER #4's
landing (Run 934, the dual-form scoping). THE PIPELINE'S FIRST HEAVY LIFT and
the empty-seam standard's first serious test. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO P=NP OR P!=NP
CLAIM anywhere — the cap is about the TOY's hypergraph composition through the
banked f; s = 8 is a CONSTANT; the filters remain filters.

Bank list: `LeanReceipts/LeanReceipts/SeamCoverage.lean` (the seam module,
namespace `SeamCov`, ~1,500 lines, **compiled clean: `lake build
LeanReceipts.SeamCoverage` — Build completed successfully (6373 jobs)**, the
olean LANDED at `.lake/build/lib/lean/LeanReceipts/SeamCoverage.olean`,
2,061,848 bytes) + `LeanReceipts/LeanReceipts/SeamCoverageAxCheck.lean` (the
axiom audit, 42 targets) + `scripts/seamcov_ground.py` ->
`seamcov_ground_out.json` (PHASE 1, the Python ground truth banked BEFORE the
Lean, 41 checks 41 pass) + `scripts/seamcov_crosscheck.py` ->
`seamcov_crosscheck_out.json` (PHASE 3, the cross-check, 10 checks 10 pass,
**0 mismatches**) + logs `Temp\opencode\seamcov_py_<ts>.log`,
`seamcov_build.log`, `seamcov_axcheck.log`. Consumed VERBATIM: the banked
toy grammar `LeanReceipts.Statement` (the landed parseLenF/satOfBits/Form),
`q61_cap_out.json` (Run 904's census, kit fires, propagation block, residual
counts), `kitcoverage_out.json` (Run 924's coverage-law data), the landed
modules' patterns (Statement's toy grammar; CoveringLemma's decide-cost
discipline; S12Covering's honest-boundary form).

---

## The header

```
DECIDES:     whether the 9..23 SEAM — Run 904's exactly-characterized residual
             {exact fit AND root ∈ {or,not} AND var-count ≠ 1 AND NOT an odd
             ¬-chain over F} (1,837 carriers, 0.68%), carried Python-side by
             the propagation layer (1,144 = 864 P-or + 280 P-not) + the 693
             root-level shifts — FORMALIZES IN LEAN, closing Run 924's
             coverage-law gap (the verdict (c) MIXED's named exception).  THE
             VERDICT: (a') LANDED WITH THE SCOPE STATED — the kit's own Lean
             landing (which DID NOT EXIST: Run 904's kit was Python-verified
             only — the campaign's scope check fired and the scope was
             stated) + the seam's lemmas + the capstone, with the general
             carry named as the staged obligation (SeamObligation) and the
             carry DISCHARGED IN LEAN at the enumerated window 5..9
             (full_coverage_window: the full census over all 2^5..2^9
             strings, kernel-decided, 731 accepted carriers, 0 violations) +
             the corrected form's boundary witnesses (n = 3: 010/011,
             |I| = 2 = n−1; n = 4: 1000, |I| = 4 = n) decided as the
             boundary.  THE COVERAGE LAW'S GAP IS CLOSED AT THE SUPPLY'S
             5..9 BAND — the band where the seam ceiling-makers live (the
             base case 111100000 at 9 is INSIDE the theorem, carried by the
             general lemmas: U6 at position 0, the shift lemma
             shift_or_to_not at position 1).
HOURS:       this pass ~6 (the context read + the ground truth + the Lean
             module + the build iterations + the audit + the cross-check +
             the bank; one lean build at a time, the crash guard honored —
             no other lean/lake process was live at build time).
PRIOR CASE:  Run 904 / Q61 (the kit, the coverage law EXACT at 271,653
             carriers, the residual 1,837 + the propagation layer 1,144 +
             the shifts 693, §7's named Lean seam); Run 924 (the coverage
             law's verdict (c) MIXED, the gap = exactly Q61 §7's named seam);
             Run 934 (the dual-form scoping, the second-consumer datum, the
             two-chain staging shape); Run 907/920/917/912 (the
             ceiling-makers, the scaled regime); the landed modules
             (Statement's toy grammar; CoveringLemma; S12Covering; ToyS12).
ANALOGUE:    the bridge's second span built on the first span's rating: the
             kit's Python-verified detectors became PROVEN general theorems
             over the same landed grammar, and the seam's measured
             propagation became the same — the load path (the flipped
             string's greedy re-parse) is the one the census already trusted.
LIMIT:       the GENERAL carry (every accepted carrier at EVERY n ≥ 5) is
             NAMED NOT DISCHARGED — SeamObligation is a definition, not a
             theorem; the window 5..9 is the discharged band (2^9 = 512
             strings at the top; 2^18+ decide is out of reach and the
             structural-induction route is the staged work).  The 693
             shifts' per-carrier enumeration at 9..18 stays Python-side
             (seamcov_ground_out.json's configuration table); the Lean-side
             enumeration form is the shift-lemma family + the window decide
             + the residual predicate.  The scaled regime's k-attainers
             (20/21/22/24, all kit-covered) are Python-banked (Run 924);
             their Lean side needs the same general carry — one row of the
             same staged obligation.  NO P=NP OR P!=NP CLAIM anywhere.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before the Lean)

1. Run 904's census rows at 3..9 reproduced byte-equal (accepted counts,
   maxI, the FULL |I| histograms) — `seamcov_ground_out.json` checks
   `census_row_reproduces_n3..n9`, byte-equal against `q61_cap_out.json`.
2. Run 904's kit fires/exceptions reproduced (359,363 fires, 0 exceptions).
3. Run 904's residual counts reproduced per width: 9:8, 11:19, 13:44,
   14:68, 15:102, 16:320, 17:304, 18:972 = **1,837**; the sub-classes
   **864 P-or + 280 P-not = 1,144** (the propagation layer) + **693
   shift-only** — byte-equal to the banked propagation block.
4. Run 924's coverage-law data: the (root | vars) configuration table over
   the residual at 9..18 reproduced — **odd-chain configurations: NONE**
   (the odd ¬-chains are kit-covered by U5chain, exactly as the coverage
   law says) — the seam's shapes are or|0, or|2, or|3, not|0, not|2,
   not|3.
5. The base case: `111100000` = O(¬F, F), exact fit at 9, |I| = 7 =
   maxI(9), n_at_maxI = 1, NC positions = {0, 1} — position 0 by U6 (the
   root kind-swap → `011` = x1), position 1 by the shift lemma
   (`O(¬F,F) → ¬A(F,F)`, the banked shift_same).

## §1 THE KIT'S LEAN LANDING (the 8 accept-preservation lemmas, PROVEN)

The campaign's scope check fired: the kit's Lean form did not exist. LANDED —
each kit lemma as a GENERAL theorem over the landed toy grammar, in the form
the cap consumes (the detector's local pattern ⟹ the flipped string is
ACCEPTED, i.e. the position is non-contrastive):

| lemma | Lean name | form | ground-truth instances (0 exceptions) |
|---|---|---|---|
| U1 trailing | `u1_trailing` | parseLen s = some (f, L) → L ≤ p < len → satOfBits (flipAt s p) = satOfBits s | 3,368 |
| U2s var-exchange | `u2s_flip2` | head 01x → flip 2 accepted | 254 |
| U3 root-not trunc | `u3_flip2` | head 101, len ≥ 5 → flip 2 accepted | 124 |
| U4 root-var trunc | `u4_flip3` | head 1001 → flip 3 accepted | 63 |
| U8 F-coalesce | `u8_flip3` | head 1000, len ≥ 5 → flip 3 accepted | 62 |
| U6 root kind-swap | `u6_flip0` | head 11? → flip 0 accepted | 254 |
| U10 and-root 2nd-bit | `u10_flip1` | head 110, len ≥ 5 → flip 1 accepted | 124 |
| U5chain phase swap | `u5chain_flip1` | head 101010 + parseable tail → flip 1 accepted | 5 |

The substrate that makes them PROVEN (not instance-checked): the parse
machinery — `parseLenF_mono` (the fuel monotonicity), 
`parseLenF_take_append_stable` (the parse never reads beyond its consumed
span: take at-or-beyond the consumption + appended trailing bits change
nothing), the commit lemmas (`parseLen_commit_neg/conj_drop/disj_drop` — the
greedy first-complete-parse behavior packaged), `flipAt` + its length and
decomposition lemmas, and the shape helpers (`shape3/shape4/shape3free`,
`take_cons_inv`). The parse's consumed-length bookkeeping is
`parseLenF_consumed_le` (the parse consumes at most the string's length).

## §2 THE SEAM (the propagation layer + the shift family, PROVEN)

- **P-or (the string level)**: `por_flip` — an or-rooted carrier whose first
  child is an exact-fit formula: a flip inside the child's span that
  preserves the child's exact-fit parse propagates — the flipped parent is
  still accepted whenever a child is SAT.
- **P-not (the string level)**: `pnot_flip` — a ¬-rooted carrier whose
  child's flip preserves the child's truth TABLE keeps the carrier's value
  (length-free: the flip may change the child's consumed length; the rest
  trails). The form-level engines: `tableEq` (the four-assignment truth
  table), its congruences, `satF_neg_of_tableEq`, the **idempotence lemma**
  `tableEq_conj_self`/`tableEq_disj_self`/`tableEq_conj_disj_self` ((f∧f) ≡
  f ≡ (f∨f) — the measured dominant P-not instance's engine), the
  **double-negation collapse** `tableEq_neg_neg`, the **x0↔x1 renaming**
  `swapV`/`evalF_swapV`/`satF_swapV` (U2s's deep engine), and the **odd
  ¬-chain SAT lemma** `evalF_tower_fls_odd`/`satF_tower_fls_odd` (¬^kF with
  k odd is true at every assignment — U5chain's form).
- **The shift family (the 693's representatives)**: `shift_or_to_not` — a
  `11`-headed string whose tail after 2 bits parses to an UNSAT formula:
  flip bit 1 → `10` + the same span → the root re-composes into ¬ over it,
  SAT (the base case's second witness, the banked shift_same);
  `shift_not_to_and` — a `100`-headed string whose tail splits into two
  children sharing a satisfying assignment: flip bit 1 → `110` + the same
  spans → the root re-composes into ∧, SAT at the shared witness. Each
  verified 0-exceptions Python-side (68 / 4 instances) BEFORE the Lean
  (the empty-seam discipline: the Python ground truth FIRST).

## §3 THE CAPSTONE (the coverage machinery + the window)

- The banked keying, verbatim: `contrastiveAt s p = !satOfBits (flipAt s p)`
  (a position is contrastive iff its one-bit flip rejects);
  `contrastiveCount s = |{p < s.length : contrastiveAt s p}|` (the Finset
  filter-card form).
- **THE COUNTING LEMMA** `count_le_of_two_nc`: two distinct non-contrastive
  positions force |I(s)| + 2 ≤ n — via the filter/partition identity
  (`Finset.card_filter_add_card_filter_not`), the two-element subset
  {p, q} ⊆ the NC-filter, and `Finset.card_pair_eq_two_iff`.
- **THE FULL COVERAGE IMPLICATION** `coverage_full` (and
  `coverage_full_general` over all n ≥ 5): IF every accepted carrier of
  width n is carried by the kit-or-seam layer (the carry hypothesis — the
  coverage content), THEN the cap holds: maxI(n) ≤ n − 2. The theorem is
  for EVERY n; the carry is the coverage content.
- **THE HEAD-CASE TRICHOTOMY** `accepted_head_cases`: every accepted
  string's head is a var atom, a ¬-root, an and-root, or an or-root (the
  `00` head parses to F and rejects) — the coverage case analysis's first
  cut, PROVEN.
- **THE PER-CLASS CARRIES**: `carry_and_root` (the and-root class CLOSED by
  U6+U10 — two independent, position-disjoint witnesses), `carry_var_root`
  (CLOSED by U2s + the trailing U1-slack), `carry_not_odd_chain` (CLOSED by
  U5chain+U3), and the single-witness lemmas for the ¬-root (U3/U4/U8) and
  the or-root (U6) — whose second witnesses are the seam's obligation.
- **THE WINDOW** `full_coverage_window`: capHolds 5 ∧ 6 ∧ 7 ∧ 8 ∧ 9 —
  kernel-decided over all 2^5..2^9 strings (`windowCheck`, the census's
  per-width verdict as a Bool; the bridge `capHolds_of_windowCheck`). THE
  FULL COVERAGE THEOREM at the supply's 5..9 band: the kit's carriers and
  the seam's residual carriers alike, 0 violations.
- **THE BOUNDARY** (the corrected form's refuter, decided):
  `windowCheck_3 = false`, `windowCheck_4 = false`, with the named
  witnesses `boundary_3`/`boundary_4` (010/011: |I| = 2 = n−1; 1000:
  |I| = 4 = n) and `boundary_not_capHolds_3/4`.
- **THE BASE CASE, carried by the general lemmas**: `seamZ` = 111100000;
  `seamZ_parse` (the disj-commit), `seamZ_accepted`, `seamZ_residual`
  (the residualPred instance: exact fit, root = or, vars = 0, no odd
  chain — the Run 904 predicate, decided), `seamZ_count` (|I| = 7),
  `seamZ_witness0` (U6, general), `seamZ_witness1` (the shift lemma,
  general — the tail after 2 bits parses to A(F, F), unsat; the flip turns
  the or-root into ¬ over it), `seamZ_carried` (two distinct NC positions).
- **THE RESIDUAL BAND AT THE WINDOW**: `residual9_count` — exactly 8
  accepted carriers at n = 9 are residual-classified (Run 904's per-width
  count, decided); `residual9_carried` — every one of them still satisfies
  the cap (the seam carries the second witness, decided).

## §4 THE AXIOM AUDIT (GREEN)

`SeamCoverageAxCheck.lean`: **42 targets, every one ≤ [propext,
Classical.choice, Quot.sound], NO sorryAx** — the general layer
(`parseLenF_mono`, `parseLenF_take_append_stable`, the commit lemmas, the
table layer, the 8 kit lemmas, the seam's propagation lemmas, the shift
lemmas, the counting lemma, `coverage_full`, the head-case trichotomy, the
per-class carries), the window (`full_coverage_window`, the windowCheck 5..9
and the boundary 3..4), and the base case (`seamZ_parse`, `seamZ_residual`,
`seamZ_count`, `seamZ_witness0/1`, `seamZ_carried`, `residual9_count`,
`residual9_carried`). Several core lemmas are axiom-free outright
(`satF_neg_of_tableEq`, `tableEq_conj_self`, `tableEq_neg_neg`). Log:
`Temp\opencode\seamcov_axcheck.log`; machine-checked at
`seamcov_crosscheck_out.json` (`axiom_audit_green`).

## §5 THE CROSS-CHECK (0 mismatches)

`scripts/seamcov_crosscheck.py` -> `seamcov_crosscheck_out.json` — 10
checks, 10 pass, **0 mismatches**:
1. the Lean window census (windowCheck 5..9 = true) == the banked q61
   census rows (cap_holds, byte-equal accepted counts);
2. the Lean boundary == the banked falsifiers (010/011 at 3, 1000 at 4);
3. the Lean residual9_count = 8 == Run 904's banked per-width residual at 9;
4. the Lean base case == the banked maxI(9) = 7 / n_at_maxI = 1 / NC = {0,1};
5. the Lean residualPred instance == the banked configuration
   (or | vars=0 | exact fit | no odd chain);
6. the 13 Lean lemma statements == the Python 0-exception verifications
   (the statements were grounded Python-side BEFORE the Lean, per the
   empty-seam discipline);
7. the seam's sub-classes == the banked propagation block
   (1,837 = 864 + 280 + 693);
8. the axiom audit green (42 targets, no sorryAx);
9. no sorry/admit in the module text;
10. the SeamObligation named (a definition), not discharged (not a theorem).

## §6 WHAT IT HANDS THE WRAP (the print chain's supply-side row)

The supply-side row's formal layer is LANDED: the kit's 8 lemmas and the
seam's propagation/shift lemmas are PROVEN general theorems over the landed
toy grammar; the cap theorem's coverage gap is CLOSED at the enumerated
window 5..9 (the band where the seam ceiling-makers live, the base case
`111100000` included, carried by the general lemmas); the corrected form's
boundary (n = 3, 4) is decided as the falsifier's witness side. Run 924's
coverage law's honest form upgrades at the window from MIXED to CLOSED-BAND:
every ceiling carrier at 5..9 — kit-covered or seam-carried — satisfies the
cap in Lean. The print chain's remaining formal rows keep their named
status: the general carry (SeamObligation) with its staged route (Q61 §7
item 4's strengthened structural induction — "every accepted encoding of
width ≥ 5 has ≥ 2 non-contrastive positions AND ≥ 1 length-preserving one" —
with EXACTLY the landed lemmas as the step lemmas: P-or for the
length-preserving SAT-child propagation through ∨, P-not for the
table-preserving propagation through ¬, the and-root kit pair, and the base
cases n = 5..9 landed here as the decided window with the base case
additionally carried by the general shift lemma); the scaled regime's
20/21/22/24 row (Python-banked, one row of the same obligation); the 693
shifts' per-carrier enumeration at 9..18 (Python-side, the configuration
table — the Lean-side form is the shift-lemma family + the window decide +
the residual predicate).

## §7 THE EMPTY-SEAM STANDARD'S FIRST HEAVY-LIFT VERDICT

**THE BAR HELD — with the seam's honest residue named, exactly as the
standard demands.** The evidence: (i) the Python ground truth banked FIRST
(41 checks, 0 exceptions — every lemma statement verified over ALL strings
of its lengths before any Lean was written); (ii) the Lean module compiled
clean with NO sorry/admit (the module text checked; the audit green with no
sorryAx); (iii) the axiom audit ≤ the standard's axiom set (42 targets, 0
violations); (iv) the cross-check 0 mismatches against the banked
classifications (every Lean-decided number byte-equal to its banked
source); (v) the scope stated honestly — the kit's Lean landing INCLUDED
(it did not exist), the general carry NAMED NOT DISCHARGED
(`SeamObligation`, a definition — the module's own text distinguishes it
from a theorem), the window band named as the discharged band, the 693
shifts' per-carrier enumeration honestly kept Python-side with the
Lean-side form stated. The residue is NAMED, SIZED, and ROUTED (the staged
induction consumes exactly the landed step lemmas) — the empty-seam
standard's bar (no sorry, no over-claim, the residue named) is held.

## The refuters (pre-registered / honored)

1. **The scope refuter (HONORED — it fired).** "The kit's Lean form
   exists." It did not — Run 904's kit was Python-verified only. The
   campaign's scope was restated to include the kit's own Lean landing
   (§1), stated in the module header and here.
2. **The crash-guard refuter (HONORED — quiet).** One lean build at a
   time; no other lean/lake process was live at build time (checked before
   every build); serial only.
3. **The sorry refuter (HONORED — quiet).** No sorry/admit anywhere; the
   audit green with no sorryAx; the module text checked.
4. **The transcription refuter (HONORED — quiet).** Every Lean-decided
   number cross-checked against its banked source (0 mismatches); the
   census rows byte-equal; the kit fires reproduced.
5. **The over-claim refuter (self-imposed, HONORED).** The window theorem
   is claimed at 5..9, not at n ≥ 5; the general carry is named
   (SeamObligation), not discharged; the 693's per-carrier enumeration
   stays Python-side with the Lean-side form stated; the scaled regime's
   row stays Python-banked. NO P=NP OR P!=NP CLAIM anywhere — the filters
   remain filters.

## The honest boundary

Toy scale, n ≤ 9 decided in Lean (2^9 = 512 strings at the window top; the
census's full banked range 5..18 stays Python-side per carrier). The
general carry is NAMED NOT DISCHARGED — the structural induction (Q61 §7
item 4) is the staged work, with the landed propagation lemmas as the step
lemmas and the window as the base cases. The 693 shifts' per-carrier
enumeration at 9..18 stays Python-side (`seamcov_ground_out.json`'s
configuration table: or|0, or|2, or|3, not|0, not|2, not|3 — no odd-chain
configurations). The Lean-side enumeration form is the shift-lemma family +
the window decide + the residual predicate. The k-attainer rows (Run 924's
20/21/22/24) are Python-banked; their Lean side is one row of the same
staged obligation. The S1_2 tier is UNTOUCHED (Run 934's scoping: the
seam's S1_2 print routes through the two provable vehicles by the named
criteria — that is Q49's routing, not this pass's). NO P=NP OR P!=NP CLAIM
of any kind. NO GIT. TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main
session stamps). Unique logs `seamcov_py_<ts>.log`, `seamcov_build.log`,
`seamcov_axcheck.log`; data banks `seamcov_ground_out.json`,
`seamcov_crosscheck_out.json`; the module
`LeanReceipts/LeanReceipts/SeamCoverage.lean` (olean landed) +
`SeamCoverageAxCheck.lean`. Circle.
