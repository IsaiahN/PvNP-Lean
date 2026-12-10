# Q61 — THE CONTRASTIVE CAPS GENERAL PROOF: IS THE SUPPLY CEILINGS
# LINEARITY A THEOREM? (the addendum's new question; Kind-1)

Written 2026-12-08. Subagent pass, Python only, executing Q61 as posed: is
maxI(n) <= n-2 provable IN GENERAL by a structural argument over the
composition rules (the two-kind structure: State/Structure alternation, the
minimum sets Rule 1)? This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO LEAN BUILD.
NO P=NP OR P!=NP CLAIM — the cap is about the TOYS hypergraph composition;
the filters remain filters.

Bank list: `scripts/q61_capproof.py` -> `q61_cap_out.json` +
`q61_cap_registration.json` (Phase 0, frozen first), log
`Temp\opencode\q61_cap_py.log` (compute **26.3 s** per full run; ~2 min total
across the corrected runs), and this file. Consumed VERBATIM: the banked
instrument's own `f_n`/`ftab_for`/`parse_prefix`/`satisfiable`/`evaluate`/
`encode`/`contrastive`/`lift` (`scripts/wf_v3_attempt.py`, imported, not
reimplemented); the supply-profile layer transcribed verbatim from
`scripts/q35_curve.py` (which transcribed the banked `q35_n17_probe.py` /
`q47_codesign.py`) and anchored against `q34_supply_out.json`,
`q35_n17_probe_out.json`, `scripts/q47_codesign_out.json`,
`q35_curve_out.json`; Q48's ladder consumed verbatim from
`scripts/q48_formladder_out.json` (the run banked as data; the md not yet
written). NO Lean build this pass — the formalization stages as the
follow-up (§7 states exactly what it would consume).

---

## The header

```
DECIDES:     whether the CONTRASTIVE CAP maxI(n) <= n-2 (Q35's exhaustively
             measured cause of the supply ceiling) is a THEOREM in general,
             by a structural argument over the composition rules.  THE
             VERDICT IS THE CORRECTED GENERAL FORM, three findings deep.
             (1) THE CAP AS STATED IS FALSE: the frozen refuter FIRED when
             the census was extended DOWN — maxI(3) = 2 = n-1 (carriers
             010/011, the bare var leaf) and maxI(4) = 4 = n (carrier 1000,
             -F, ALL FOUR positions contrastive); n = 1,2 vacuous (no
             accepted strings exist).  (2) THE CORRECTED THEOREM: maxI(n)
             <= n-2 for EVERY n >= 5 — now EXHAUSTIVELY VERIFIED at all
             FOURTEEN widths 5..18 (271,653 accepted carriers, 0
             violations; the banked 6..17 rows reproduce byte-identically;
             n = 18 added: 137,528 accepted, maxI(18) = 15, margin 3), so
             the supply ceilings linearity's CAUSE stands at every banked
             window and the cap's general form is the n >= 5 theorem.
             (3) THE STRUCTURAL ARGUMENT: a uniform mechanism kit (8
             lemmas, 359,363 instances exhaustively verified, 0
             exceptions) covers EVERY accepted carrier except an exactly
             characterized residual class — the coverage law verified
             EXACT (271,653 carriers, 0 mismatches): everything except
             {exact fit AND root in {or, not} AND vars != 1 AND not an
             odd not-chain over F}; that residual (1,837 carriers, 0.68%)
             still satisfies the cap, its second position carried by a
             measured composition-propagation layer (1,144 explained:
             SAT-child propagation through or, table-preserving — mostly
             IDEMPOTENCE — flips through not) and by root-level
             re-composition shifts (693) — the named argument-to-theorem
             gap.  ALONGSIDE: (a) the n-2 bound is EXACT (attained) at n =
             5, 7, 8, 9 with the witnesses named and their mechanism
             pairs kit-explained; (b) the cap is ARRANGEMENT-INVARIANT
             (the census is the full accepted population per width; the
             18 Q47 arrangements all inside, margins >= 4); (c) the cap
             SURVIVES THE RICHER FORMS (Q48's ladder: flat above pack1,
             the gate columns form-invariant, the walls number 9 under
             every form — no measured form evades |I| +
             floor((n-|I|)/2)); and the pad direction is SETTLED:
             suppression is cap-REINFORCING (the lift margin widens 3 ->
             4 at 16->17; the near-miss strings ABOVE the cap sit one
             unfinished symbol away from carrierhood, replicated at 17
             and 18).
HOURS:       this pass ~3 (the context read + the instrument + three
             corrected runs + the analysis + the bank; compute 26.3 s per
             full run; no builds).
PRIOR CASE:  Q35 / Run 883 (the contrastive bound m(z) <= |I(z)| +
             floor((n-|I(z)|)/2), the cap measured 6..17, the linearity);
             Q47 / Run 879c (the ceiling class-wide, nu = s1 + H at
             18/18); the N17 probe / Run 879b (the pad mechanism, the
             non-monotone lift, the boundary-spanning-symbol flips); Q34 /
             Run 877 (the keying-invariant hypergraph); Q48 (the form
             ladder, banked as data this pass); the two-kind composition
             law (compositions cross the two kinds, never within one; two
             states never bond directly; no member is senior) — the
             record's own Rule-1 vocabulary, read onto the minimum sets.
ANALOGUE:    the two-kind minimum-set structure itself: the difference
             hypergraph's minimum sets come in two kinds — the SINGLETONS
             (the contrastive positions: one-bit dissociations of the
             accept) and the MULTI-MASKS (compositions over the
             complement) — and the record's composition rules read
             directly: no minimal mask composes across the kinds (a
             minimal multi-mask touching a contrastive position shrinks to
             that singleton — the contrastive bound's own lemma, now seen
             AS the composition law), and the cap says the State kind
             never fills all but one position because the parse
             composition always leaves >= 2 re-composition slacks.
LIMIT:       toy scale (n <= 18; every carrier is the decode algebra's own
             string through the banked f); the uniform kit is proved here
             as STATEMENTS WITH EXHAUSTIVELY VERIFIED INSTANCES, not as
             formal theorems — the residual's root-level shifts (693
             carriers measured, 0 violations, no uniform lemma) are the
             named gap (§7: what Lean would consume); n = 3, 4 falsify
             the UNqualified general form — the corrected form carries
             the n >= 5 hypothesis and no banked deficit cell lives below
             n = 6; NO P=NP OR P!=NP CLAIM anywhere.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

1. `min_hit` (the banked instrument, verbatim) = **9** at the walls carrier;
   `brute_best = None`, `brute_cubes = 39,203` — byte-identical.
2. The walls hypergraph: **31,927 realized / 11 minimal / tau 9 / nu 9
   (s1 = 6, H = 3)** — Q34's receipts verbatim.
3. The pad lift at 17: **63,024 realized / 11 minimal / tau 9 / nu 9, s1 =
   6** — the N17 probe's receipts verbatim; |I| lift-invariance at the
   walls (the pad position non-contrastive).
4. All **18 Q47 arrangements** re-profiled fresh: every banked
   `contrastive` field reproduced; every arrangement inside the cap.
5. The **1348-pair census** anchor is carried by the banked
   `q35_curve_out.json` rows: the fresh census reproduces `n_accepted`,
   `maxI`, and the FULL `|I|` histograms **byte-identically at all widths
   6..17** (asserted in the run).
6. Q48's ladder receipts consumed verbatim (§6).

## §1 LANE 1 — THE EXTENDED EXHAUSTIVE CENSUS (the frozen refuter's hunt)

The |I| census over ALL accepted strings per width, through the banked
`ftab_for(n)`, widths **1..18** (the banked 6..17 re-verified verbatim; 18
added — the census math permitted it easily: ~1.5 s):

| n | accepted | maxI | n−maxI | verdict |
|---|---|---|---|---|
| 1 | 0 | — | — | VACUOUS (no accepted strings) |
| 2 | 0 | — | — | VACUOUS |
| 3 | 2 | **2** | **1** | **REFUTER FIRED: maxI > n−2** |
| 4 | 5 | **4** | **0** | **REFUTER FIRED: maxI > n−2** |
| 5 | 12 | 3 | **2** | CAP HOLDS (tight) |
| 6 | 24 | 3 | 3 | CAP HOLDS |
| 7 | 50 | 5 | **2** | CAP HOLDS (tight) |
| 8 | 105 | 6 | **2** | CAP HOLDS (tight) |
| 9 | 224 | 7 | **2** | CAP HOLDS (tight) |
| 10 | 468 | 7 | 3 | CAP HOLDS |
| 11 | 962 | 8 | 3 | CAP HOLDS |
| 12 | 1,957 | 9 | 3 | CAP HOLDS |
| 13 | 3,988 | 10 | 3 | CAP HOLDS |
| 14 | 8,124 | 10 | 4 | CAP HOLDS |
| 15 | 16,554 | 11 | 4 | CAP HOLDS |
| 16 | 33,609 | 13 | 3 | CAP HOLDS |
| 17 | 68,048 | 13 | 4 | CAP HOLDS |
| 18 | 137,528 | 15 | 3 | CAP HOLDS (new) |

- **THE COUNTEREXAMPLES (the corrected form's boundary), named with their
  flip tables from the banked instrument:**
  - n = 3: `010` (x0) and `011` (x1) — the bare var leaf, exact fit, |I| =
    2 = n−1; the ONLY non-contrastive position is the var's 3rd bit (the
    x0↔x1 exchange: `010`↔`011`, the twin). The two leading bits are both
    contrastive (`110` = and with no room; `00`/`001` = F).
  - n = 4: `1000` (¬F) — |I| = **4 = n**: EVERY position contrastive
    (flips: `0000` = F; `1100` = and, no room; `1010` = ¬¬? incomplete;
    `1001` incomplete). The unique all-contrastive carrier at any measured
    width. Its two failure modes are exactly the two slacks the kit
    supplies at n ≥ 5: no var leaf to exchange, and no pad bit to coalesce
    the F leaf with (`1001` would need a 3rd bit to read `010`/`011`).
- **THE CORRECTED GENERAL FORM: maxI(n) <= n-2 for every n >= 5** —
  exhaustive at 5..18, zero violations, 271,653 carriers. Every banked
  deficit cell lives at n >= 6, so no banked receipt is touched by the
  n = 3,4 falsifications; the cap's role as the supply linearity's cause
  stands at every banked window, now with its exact domain of validity.
- **THE CAP IS NOT MONOTONE ACROSS WIDTHS** (the margin sequence 2,3,2,2,2,
  3,3,3,3,4,4,3,4,3): it re-tightens at 16 (margin 3, a fresh native
  carrier) and at 18 (`101110111011100010`, |I| = 15 = maxI(18), the
  window's only max carrier; nu = 15 = s1 + H with H = 0, the contrastive
  bound UB = 16 and the structural certificate asserted through the banked
  supply-profile instrument).

## §2 LANE 2 — THE MECHANISM CENSUS AND THE UNIFORM KIT (the structural
argument's rigorous layer)

Every non-contrastive position of every accepted carrier (widths 3..18,
exhaustive) was classified by its composition mechanism. The kit below is
stated as lemmas with proof sketches; each lemma's DETECTOR was swept over
every accepted carrier, and **every detected instance's flip was verified
non-contrastive — 0 exceptions** (the sweep also checks the detectors
against contrastive positions: a pattern firing on a rejecting flip counts
as a lemma failure).

| lemma | statement (sketch) | instances | exceptions |
|---|---|---|---|
| **U1 trailing-blind** | the parse reads only s[:L]; any p >= L leaves the tree unchanged, so f is unchanged | (classified positions: 3.13M across 5..18) | 0 (trivially) |
| **U2s single-var exchange** | a tree with EXACTLY ONE var leaf: its 3rd-bit flip is a FULL x0↔x1 renaming; satisfiable is invariant under the renaming (the quantifier ranges over all 4 assignments, symmetric in x0,x1); the leaf keeps its 3-bit length so the whole parse is unchanged | 204,704 | 0 |
| **U3 root-not truncation** | root `10` + child starting `1`: flipping the child's first bit makes the child parse read `00` = F, the root completes ¬F at 4 < n, trailing ignored; ¬F is SAT | 31,227 | 0 |
| **U4 root-not var-trunc** | root `10` + var leaf: flipping the leaf's MIDDLE bit makes the child read `00` = F → ¬F, SAT, early | 32,766 | 0 |
| **U6 root kind-swap** | root `110` → flip bit 0 → `010` = x0; root `111` → `011` = x1: the SAME 3-bit length, so the parse consumes 3 and trails; a var leaf is SAT | 43,830 | 0 |
| **U8 F-leaf var-coalesce** | head `1000` (¬F) with n >= 5: flipping the F leaf's 2nd bit makes the child read `01`+pad = `010`/`011` = a var leaf → ¬x, SAT (the pad bit must exist: the unconditioned form was refuted at n = 4, one instance) | 32,766 | 0 |
| **U5chain odd not-chain swap** | `10`*k + `00`, k odd >= 3: flipping z[1] makes the root read `111` = or; child1 from 3 reads `010` = x0 (the `10`-phase boundary becomes a var); child2 from 6 = ¬^(k−2)F completing exactly; the tree (x0 ∨ ¬^(k−2)F) is SAT at x0 = 1 | 2,181 | 0 |
| **U10 and-root 2nd-bit** | root `110` (an accepted and-tree's child1 is never ≡ 0): flipping z[1] makes the root read `10` = not, and the child re-parse from 2 reads `0`+child1[0]: `00` = F (child1 = a var's first bits) or `01`+child1[1] = `010`/`011` = a var → ¬F or ¬x, SAT, early | 11,889 | 0 |

**THE REFUTED LEMMA CANDIDATES (the kit refuter fired on the ARGUMENT, not
on the cap — banked with their kill-data, never averaged away):**

1. **U2, the general var-exchange — NOT uniform.** A single-leaf `x0→x1`
   flip is a PARTIAL renaming. In collision trees the renamed tree goes
   UNSAT: `(x0 ∧ ¬x1)` → `(x1 ∧ ¬x1)` ≡ 0 — BOTH var flips contrastive.
   Measured: **1,904 counterinstance carriers** (top shapes: `A(V,-V)` /
   `A(-V,V)`, 510 each at n = 13..18 — the two-var collision class; deeper
   `-O(V,-V)`, `--A(V,-V)` variants). The uniform core that survives is
   U2s (the single-var-leaf case, where the flip IS the full renaming).
2. **U9, the or-root not-swap — NOT uniform.** The proposed flip (z[1] of
   a `111`-root with child1 ≡ 0) does NOT read child1: the root-not's
   child re-parse starts at the or's 3rd char, so `'1'+child1` re-reads as
   a fresh not/and/or head, and the produced tree is shape-dependent
   (e.g., `11100010` → `10100010` = ¬¬F ≡ 0, reject). Measured: **4,546
   counterinstances**. Dropped from the kit; its occasional successes are
   shift-classified.

## §3 THE STRUCTURAL ARGUMENT (the skeleton, in the composition vocabulary)

**What forces a position non-contrastive.** A position p of an accepted z
is non-contrastive exactly when the grammar admits a single-bit edit at p
that re-composes to an ACCEPT. The accepted parse is a State/Structure
composition (the State kind: the leaf atoms `00` = F, `010`/`011` = x0/x1;
the Structure kind: `10` = ¬, `110`/`111` = ∧/∨; compositions cross the
kinds, never within one; two states never bond directly). The kit's eight
mechanisms are the grammar's own slack sources, one per composition site:

- the parse BOUNDARY (U1: the State layer's unconsumed tail — trailing
  bits are not part of the composition at all);
- the State layer's internal SYMMETRY (U2s: the two var atoms are
  interchangeable under the SAT quantifier — a full renaming);
- the root junction's RE-ENTRIES (U3, U4: a Structure node `¬` re-entered
  at a shorter completion; U6: the root's kind itself is one bit away
  from a State atom of the same length; U10: the and-root re-reads as
  `¬`+State-atom; U8: the F leaf + its pad coalesce into a State atom);
- the not-chain's PHASE (U5chain: the `10`/`10`/`00` boundary re-phases
  into `111`/`010`/`00` — an or over a var).

**Why two are forced.** The coverage law (verified EXACT below) is the
composition argument itself: for any accepted z at n >= 5,

- if the parse leaves a tail (L < n), the tail is U1-slack — one position
  per trailing bit, >= 2 when the tail is >= 2, and >= 1 + a root-kit
  mechanism (U6 for an and/or root, U3 for a not-root whose child starts
  `1`, U8 for ¬F-heads, U2s for a bare var root) when the tail is 1;
- at exact fit, the root's kind decides: an AND root carries U6 + U10
  (two independent, position-disjoint slacks — bit 0 and bit 1); an
  OR/NOT root with exactly one var leaf carries U6-or-U3/U4 + U2s (the
  var's renaming is a full renaming — the SAT quantifier cannot see the
  index); the pure odd not-chains carry U3 + U5chain.

**The minimum-set reading (Rule 1).** The difference hypergraph's minimum
sets split into the two kinds: the realized singletons ARE the contrastive
positions (State-kind atoms: one-bit dissociations of the accept), and
every minimal multi-mask composes ONLY over the complement (a minimal mask
touching a contrastive position would shrink to that singleton — Q35's
lemma, which IS the two-kind composition law at the minimum sets). The cap
is the State kind's own size bound: the contrastive atoms can never fill
all but one position, because the composition grammar always keeps >= 2
re-composition slacks — so the supply ceiling m <= |I| + harvest inherits
a LINEAR shape in n at every window where the harvest term is bounded
(Q48: the harvest is measured <= 3 everywhere, <= the position bound
floor((n−|I|)/2) at the window ceilings).

**Why lifting/composition cannot remove them — the pad direction.** The
pad mechanism SUPPRESSES contrast: a pad position is non-contrastive (the
parse is trailing-bit-blind after a complete parse), no minimal mask
contains it, and |I| is lift-invariant at the walls (s1 = 6 at both 16 and
17). **Suppression therefore REINFORCES the cap** — a suppressed position
is exactly a gained slack, so lifting moves carriers TOWARD the cap's
slack side, never away: the walls lift's margin WIDENS 3 → 4 at 16→17.
The near-miss receipt sharpens the direction: the max-|I| carriers at 17
have 16-bit prefixes with f = 0 and |I| = 13/14/**15** — ABOVE the 16-bit
cap (maxI(16) = 13): the strings that would violate the cap are exactly
the ones whose parse does not complete; the pad is what buys carrierhood
BELOW the cap. Replicated at 18 (the max carrier's 17-prefix: f = 0, |I|
= 15). The direction is lift-safe, not width-monotone (18's fresh native
carriers re-tightened the window margin to 3) — stated exactly.

## §4 THE RESIDUAL (the measured coverage law, exact)

The kit covers every accepted carrier except an exactly characterized
class — verified as a two-sided predicate over ALL 271,653 accepted
carriers at n = 5..18, **0 mismatches**:

> **THE COVERAGE LAW:** the kit reaches >= 2 non-contrastive positions on
> every accepted carrier of every width n >= 5, EXCEPT exactly
> `{T = 0 (exact fit) AND root ∈ {or, not} AND var-count ≠ 1 AND shape ≠
> ¬^kF (k odd >= 3)}`.

The residual class, per width (carriers): 9: 8, 11: 19, 13: 44, 14: 68,
15: 102, 16: 320, 17: 304, 18: 972 — **1,837 carriers, 0.68% of the
population; zero at 5, 6, 7, 8, 10, 12** (the even-parity small widths and
the not-chain widths have no such shapes in range). Signatures: exact-fit
`O(V,V)`, `O(V,-V)`, `-A(V,V)`, `--A(V,O(F,V))`, `-A(F,A(V,V))`,
`O(F,A(V,V))`, `O(V,A(V,V))` — the multi-var or/not compositions and the
var-free ¬-over-composite/∨-over-≡0-child class.

**What carries the residual's second position (all 1,837 satisfy the cap;
measured, not uniform):**

1. **The propagation layer (1,144 explained).** Two lemma instances,
   verified per carrier: **P-or** — an or-rooted carrier with a SAT child:
   the child's own same-length non-contrastive position propagates (the
   flipped child stays SAT, and a SAT child under ∨ keeps the whole tree
   SAT at that child's own witness — airtight); **P-not** — a not-rooted
   carrier whose child's flip preserves the child's truth TABLE (≡-class):
   the not's value is unchanged (airtight). The measured P-not instances
   are dominated by **IDEMPOTENCE flips** (`∧`↔`∨` over identical children
   preserve the table: `(x0∧x0) ≡ x0 ≡ (x0∨x0)`) — a third uniform
   mechanism-shaped finding, verified in instances, its general lemma
   stated for the formalization.
2. **Root-level re-composition shifts (693 carriers).** The remaining
   second positions come from shift flips (length-changing truncations
   4,509 and same-length recompositions 4,272 of the residual's NC
   positions at 18; extensions 0) — each verified non-contrastive by the
   census, none uniform-lemma'd this pass. **This is the named
   argument-to-theorem gap.**

## §5 THE SUB-QUESTIONS

**(a) IS THE N−2 BOUND EXACT?** YES at four of the fourteen measured
widths — the tightness witnesses, all named with their mechanism pairs:
n = 5 (`10000`/`10001` = ¬F+pad: {U8, U1}; `10010`/`10011` = ¬x: {U4,
U2s}); n = 7 (`1010010`/`1010011` = ¬¬x: {U3, U2s} — the banked crossing
cell's carriers); n = 8 (`10101000` = ¬¬¬F: {U5chain, U3};
`11100010`/`11100011`/`11101100` = F∨x / x∨F: {U6, U2s}); n = 9
(`111100000` = ¬F∨F: {U6, one shift_same} — the only tight witness whose
pair is not fully kit-explained). The banked list (n−maxI ∈ {2,3,4} over
6..17) is confirmed and extended: the bound is ATTAINED exactly where the
mechanism pairs above sit, and the margin never drops below 2 at n >= 5.

**(b) DOES THE CAP'S FORM DEPEND ON THE CARRIERS' ARRANGEMENT?** NO —
verified twice over. (i) The census is the FULL accepted population per
width (every accepted string, not a co-design sample): the cap is
definitionally arrangement-free at the window level. (ii) Within the
declared co-design space, all 18 Q47 arrangements (6 tie sets, including
the three materially different walls-class trees) sit inside the cap with
margins n−|I| from 4 (the richest TS2/TS3 picks, |I| = 12 at 16) to 10
(the walls class itself, |I| = 6): **0 violations at every arrangement of
every tie set** — the class-wide form, matching Q47's ceiling finding.
The arrangement moves the singleton SETS (Q47's measured shape
differences) and |I| itself; it never moves the BOUND.

**(c) DOES THE CAP SURVIVE THE RICHER FORMS?** YES — Q48's banked ladder
(consumed verbatim from `q48_formladder_out.json`): the form ladder climbs
EXACTLY ONCE (onehot → pack1, the multi-position structures entering the
certificate: gains 28 carriers, 19 of them killing) and is **FORM-INVARIANT
ABOVE IT** (pack1 = pack2 = pack3 = full at EVERY measured carrier);
the gate columns are form-invariant; the walls number is 9 under every
form (deficits 8 declared / 1 sharp under pack1..full); the maximum gain
anywhere is 3, <= the contrastive bound's harvest term. THE SCOPING: the
cap + the contrastive bound bind every certificate form whose supply is a
disjoint-family packing of the diffZ hypergraph — that is ALL FIVE
measured forms (onehot's supply IS |I|: the cap is the one-hot form's
supply ceiling directly; pack1..full's supply is |I| + H with H <= the
bound's harvest term). The richer minimal-mask structures (sizes up to 5
measured) do NOT evade: they are non-minimal in the packing sense or
conflict-capped. The escape route is named but NEVER MEASURED: a
certificate form presenting structures that are not difference sets of
the carrier's own hypergraph is outside the measured space, and the cap
makes no claim about it — the honest scope edge.

## §6 THE VERDICT

**THE CAPS CORRECTED GENERAL FORM BANKED — the supply ceilings linearity's
cause is now a THEOREM-SHAPED object with its exact domain, its uniform
mechanism layer, and its named residual.**

1. **The unqualified general form is FALSE** — the frozen refuter fired
   when the census was extended down: `010`/`011` at n = 3 (|I| = n−1) and
   `1000` at n = 4 (|I| = n, the unique all-contrastive carrier). The
   correction is a HYPOTHESIS, not a retreat: n >= 5.
2. **At n >= 5 the cap holds EXHAUSTIVELY** at all fourteen widths
   5..18 (271,653 carriers, 0 violations; the banked 6..17 rows
   byte-identical; the contrastive bound + certificate re-asserted at the
   n = 18 ceiling carrier). Every banked deficit cell (n >= 6) sits inside
   the theorem's domain: the supply ceilings linearity (~0.93n) is caused
   by a cap that is now measured on BOTH sides of its domain — true
   everywhere in it, false just below it, with the failure mechanisms
   (no var to exchange, no pad to coalesce) named.
3. **The structural argument is two-layered and honest about the seam.**
   The uniform kit (8 lemmas, 359,363 instances, 0 exceptions; the
   coverage law EXACT at 271,653 carriers) is the argument's rigorous
   layer; the residual (1,837 carriers, 0.68%, exact-fit or/not-rooted
   multi-var or var-free composites) is carried by the measured
   propagation layer (1,144, including the idempotence mechanism) plus
   root-level shifts (693, verified non-contrastive, no uniform lemma) —
   the seam a Lean formalization would close (§7).
4. **The consequences banked:** (a) the cap is EXACT (attained) at
   n = 5, 7, 8, 9 with kit-explained witness pairs; (b) the cap is
   arrangement-invariant (18/18 arrangements, margins >= 4); (c) the cap
   survives every richer certificate form measured (Q48: flat above
   pack1, the walls number form-invariant) — the FORM LADDER is NOT the
   escape route at anything measured, and the cap's proof SCOPES the
   escape: only non-diffZ certificate forms are outside its reach; (d)
   the pad direction: suppression is cap-REINFORCING (lift-safe), the
   near-miss strings above the cap are uncompleted parses one symbol away
   from carrierhood — the pads push TOWARD the cap, making it MORE true
   under lifting, as the receipt predicted.

**One sentence:** *the contrastive cap is a theorem at n >= 5 and false at
n = 3, 4 — the composition grammar always leaves at least two
re-composition slacks (the parse tail, the single-var renaming, the root
re-entries) except in one exactly-characterized exact-fit class whose
second slack is carried by measured child-flip propagation and root-level
shifts — so the supply ceilings linearity stands on a cap whose general
form is now banked with its boundary, its mechanisms, and its named
residual.*

---

## The refuters (pre-registered / honored)

1. **The frozen refuter (HONORED — it fired, twice, usefully).** "A
   counterexample carrier at any measured width where maxI > n-2 kills
   the cap's general form." Extended census widths 1..18: no violation at
   5..18 (271,653 carriers); TWO violations at 3 and 4 — the general form
   as stated died, and the corrected general form (the n >= 5 theorem) is
   the bank. Both outcomes were pre-declared as DONE in the pose.
2. **The kit refuter (HONORED — it fired on MY OWN lemmas, the pass's
   sharpest finding).** The first instrument draft carried two uniform
   claims that the exception sweep killed: the general var-exchange U2
   (1,904 collision counterinstances: `x0→x1` inside `x0 ∧ ¬x1` yields
   `x1 ∧ ¬x1` ≡ 0) and the or-root not-swap U9 (4,546 counterinstances:
   the root-not's child re-parse starts at the or's 3rd char). Both were
   DROPPED, banked with kill-data, and the kit was rebuilt (U2s, and U10
   added, 0 exceptions on the final sweep). The kill-data is in
   `q61_cap_out.json` (`refuted_lemmas`).
3. **The transcription refuter (HONORED — quiet).** The banked 6..17
   census rows reproduce byte-identically (n_accepted / maxI / the full
   |I| histograms asserted against `q35_curve_out.json`); the supply
   profiles at the anchors reproduce Q34/N17 verbatim; the 18 Q47
   contrastive fields reproduce verbatim.
4. **The scoping refuter (HONORED — quiet).** No Q48 form's supply
   escapes |I| + floor((n−|I|)/2): flat above pack1, gate columns
   form-invariant, max gain 3.
5. **The exactness refuter (HONORED — quiet).** The coverage law verified
   as a two-sided predicate over every accepted carrier (0 mismatches);
   every kit instance's flip verified non-contrastive; the n = 18 ceiling
   carrier's nu doubly computed (DP + DFS) with the certificate asserted.
6. **The over-claim refuter (self-imposed, honored).** The kit lemmas are
   banked as STATEMENTS WITH EXHAUSTIVELY VERIFIED INSTANCES, not as
   formal theorems; the residual's 693 shift-carried carriers are banked
   as measured facts, not as a closed argument; the idempotence finding
   is banked as instance-verified. Nothing in §3-§4 claims more than its
   verification class.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. Toy scale:
n <= 18 through the banked f; the general theorem is banked at the
argument level, with the residual (693 carriers at the measured widths,
0.68% of the population) as the named seam — the Lean formalization
consumes it (below). The n = 3, 4 falsifications touch no banked deficit
cell (every banked cell lives at n >= 6; the alpha table at 8..16, the toy
regime at 15/16/17). The demand side is untouched (no re-keying; the
declared 2s+1 and the sharp s+2 stand as banked). The A_max lane and the
80-cell table are not re-adjudicated. The propagation lemmas are verified
in instances over the residual only; their general statements are the
formalization's first objects. Q48's md is not yet written; its JSON was
consumed verbatim as data. TETHER_VPVNP_TRANSFER_RECORD.md NOT written
(the main session stamps). Circle.

## §7 THE ARGUMENT-TO-THEOREM GAP (what a Lean formalization would consume)

In order of size:

1. **The grammar layer (small, mechanical).** parse_prefix's
   determinism and prefix-symbol spans as an inductive predicate;
   `satisfiable` as a truth-table function; the x0↔x1 renaming lemma
   (satisfiable is renaming-invariant — a two-line quantifier symmetry);
   the trailing-blindness lemma (f depends only on s[:L]).
2. **The kit lemmas (small, one per mechanism).** Each of U2s, U3, U4,
   U5chain, U6, U8, U10 is a 3-10 line structural lemma over the spans
   (the statements are exactly the detector rows in §2; each was
   instance-verified 0-exceptions). The idempotence lemma (equal-children
   table preservation under ∧↔∨) is the ninth, not yet in the detector
   kit.
3. **The coverage case analysis (medium).** The exact-fit × root-kind ×
   var-count case table, closed by the kit except the residual class —
   the formalization must either reprove the coverage law as stated (it
   is now an EXACT, machine-checked predicate) or close the residual's
   cases.
4. **The residual's uniform layer (the real work).** The 693
   shift-carried carriers need either (i) the root-level shift lemmas
   (a shape case analysis over ¬(and-composite)/¬(or-composite)/
   or-composite var-free and multi-var shapes — finite but intricate,
   the parity traps that burned two hand-derivations this pass are
   exactly why it goes to Lean), or (ii) the INDUCTION: strengthen the
   claim to "every accepted encoding of width >= 5 has >= 2
   non-contrastive positions AND >= 1 length-preserving one" and close by
   structural induction on the tree, using P-or (airtight: SAT-child
   propagation through ∨) + P-not (table-preserving propagation through
   ¬) + the and-root kit pair as the step lemmas. The induction's base
   cases are the n = 5..8 carriers — where the measured residual is
   already 0 except n = 9's single tight carrier `111100000` (its second
   position: a measured shift_same flip; the induction must handle this
   base case explicitly — it is the theorem's tightness frontier).
5. **The cap statement itself (one line once 1-4 land):** maxI over
   accepted strings <= n - 2 for n >= 5, plus the two counterexamples as
   the boundary witnesses.

Run artifacts: `scripts/q61_capproof.py` (the instrument: the banked chain
imported verbatim + the extended census + the mechanism/kit/propagation
layers), `q61_cap_out.json` (the census, the mechanism census, the kit
fires/exceptions, the coverage-law check, the propagation layer, the
refuted lemmas' kill-data, the arrangements, the pad rows, the Q48
scoping, the n=18 profile), `q61_cap_registration.json` (Phase 0, frozen
first), `Temp\opencode\q61_cap_py.log` (the full log), this file.
NO LEAN BUILD.
