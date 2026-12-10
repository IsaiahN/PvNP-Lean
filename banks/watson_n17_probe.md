# Q35 FEED — THE N=17 LIFT PROBE (the decomposition's empirical check + the supply curve's second point)

Written 2026-12-08. Subagent pass, Python only, executing THE N=17 LIFT PROBE
as posed (PROMOTED per the queue update): one structured stage-1 search at
n = 17, three outputs per search. The pad lever is RE-PRICED FIRST with the
new purpose stated (below, §R) — Run 873b priced and rejected the pad lever
for the v3 registration's purposes; this probe is a DIFFERENT PURPOSE and
the re-pricing was frozen in `n17_registration.json` BEFORE the probe ran.
This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session
stamps). NO LEAN BUILD. NO P=NP OR P!=NP CLAIM — the probe is about the
TOY's instance at n = 17; the filters remain filters.

Bank list: `scripts/q35_n17_probe.py` -> `q35_n17_probe_out.json` +
`q35_n17_probe_py.log` (compute **2.7 s**), `scripts/q35_n17_followup.py`
(the mechanism note + the blast radius), `n17_registration.json` (Phase 0,
frozen first), and this file. Consumed verbatim: the banked instrument's own
`f_n`/`ftab_for`/`min_hit`/`brute_cube_search`/`contrastive`/`decodable`
(`scripts/wf_v3_attempt.py`, imported, not reimplemented), the on-disk
carrier and gamma (`wf_attempt3_out.json`, `new_form_gammas[0]`), and Q34's
banked receipts (`q34_supply_out.json`).

---

## The header

```
DECIDES:     the DECOMPOSITION's empirical check at the first finite-size
             step (n = 16 -> 17, s = 8 fixed, the declared gate keying,
             demand 2s+1 = 17 s-based hence n-independent). MEASURED:
             (a) the UNIVERSE FLOOR VANISHES EXACTLY (1 -> 0; the demand's
             arithmetic holds: 17 hostable structures on 17 positions);
             (b) the SHORTFALL GROWS BY EXACTLY 1 (7 -> 8; nu(17) = 9 —
             the packing HOLDS at its n=16 value and the universe outruns
             it); the deficit's TOTAL is N-STABLE at 8 while its
             composition moves wholesale to the carrier side
             (d(16) = 8 = 1+7 -> d(17) = 8 = 0+8) — Q34's inheritance
             prediction ("at larger n with s fixed the whole deficit
             becomes carrier-structural") CONFIRMED at the first step;
             (c) k(17) = 9 EXACT at the gate keying (DP + DFS agree; the
             landed gamma is a max-packing at 17) — the supply curve is
             FLAT between its first two points (16,9) and (17,9); the
             gate-keyed NO side HOLDS at 17 (min certifying cube 13
             gates, 0 within 8 gates, 0 within 8 literals). PLUS the
             measured VALUE-SPLIT receipt: the +1 lift flips 830 parses
             (568 zero-pad + 262 one-pad; 586 distinct strings; ALL
             0->1, never 1->0; ALL in the parse-incomplete class; the
             boundary-spanning-symbol mechanism named) with ZERO effect
             on the packing skeleton (all 11 minimal edges unchanged,
             the landed gamma 9/9 intact, tau = 9, nu = 9) — the Run
             872b caveat MEASURED, its cost at this lift zero on every
             quantity this probe's purpose consumes.
HOURS:       this pass ~1.5 (the instrument + the follow-up, 2.7 s
             compute; read + arithmetic + bank; no builds).
PRIOR CASE:  Q34 / Run 877 (m = 9 EXACT at the gate keying; d = 8 = 1+7;
             tau = 9; the hypergraph keying-invariant; the supply ceiling
             6+3 structural; the sharp wit <= size+1 datum); Attempt 3
             (the (0,0) carrier lit; the landed gamma; the n=15 lift's
             pad-bit NON-contrastive datum); Run 872b (the value-split
             caveat: 18 flipped parses at n16-s20 — measured HERE at the
             +1 lift); Run 873b (the pad lever priced and REJECTED for
             the v3 registration's purposes — re-priced in §R); Run 820 /
             863 (the padslot theorems; the flip dichotomy: SAT-completion
             flips, UNSAT-completion keeps).
ANALOGUE:    the finite-size scaling datum (the first two points of the
             supply curve at fixed s); the decode algebra's own boundary
             mechanics (the symbol table's lengths at the 16/17 boundary —
             the banked parser's symbol set, consumed verbatim).
LIMIT:       toy scale (ONE carrier, ONE instance, ONE +1 step at s = 8);
             the flip census covers the 2^16 embedded strings' ±1 pads
             only; the curve's shape beyond two points is Q35's object;
             the declared 2s+1 demand stands as the test's basis (the
             sharp s+2 arithmetic banked as a datum, not adopted — the
             restart rule); the certifier-side instrument is the cube
             class (the general class carried by wit >= tau, wit <=
             size+1); the packing searches are exact and completed.
```

---

## §R THE PAD RE-PRICING RECEIPT (stated BEFORE the probe ran; frozen in Phase 0)

**The old pricing (Run 873b, carried).** The pad lever was priced and
REJECTED for the V3 REGISTRATION'S purposes: the emission (the pad-value
lever at <= 1 bit on the lift-affected class, rejected for determinism
simplicity) and the stability singleton's relocation (the lift moved the K2
singleton 14 -> 15 rather than dissolving it — banked as Trap B at the
newly named step). Those rejections bind EMISSIONS and the registration's
clause structure.

**The NEW purpose (the re-pricing's basis, stated before the probe).** The
n=17 probe is the decomposition check + the curve point, NOT emission: no
census cell is emitted at 17, no registration clause touches the lift, no
determinism surface changes. The lift-to-17 is an INSTRUMENT. Re-priced
costs:

1. **The arithmetic cannot break.** The demand 2s+1 = 17 is s-based, hence
   n-independent; the universe bound at 17 is 17 >= 17, so the floor term
   is 0 by arithmetic REGARDLESS of any value flip. The lift's arithmetic
   is not at risk — no prohibitive cost exists on this side.
2. **The value-split caveat (Run 872b) is MEASURED, not assumed.** The
   banked caveat: the zero-pad is NOT value-invariant for the value split
   (18 flipped parses at n16-s20). The probe counts every flip between
   width 16 and width 17 on the embedded strings exhaustively (§2) — the
   caveat's letter is CONFIRMED (flips are real: 830) and its blast radius
   is measured to be ZERO on the packing skeleton (§3). No invariance was
   assumed anywhere in the probe.
3. **The compute is exact and trivial.** 2^17 strings; exact tau (ascending
   scan); exact nu by two independent methods (the 2^17-state subset DP +
   a pruned DFS); the gate-keyed budget instrument over all 2^17 subsets.
   2.7 s total.

**VERDICT: the re-priced cost is NOT prohibitive — the probe RAN** (the
three-outputs-per-search economics stand: one structured search, three
outputs, 2.7 s).

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

- `min_hit` (the banked instrument, verbatim) = **9** at the (0,0) carrier;
  `brute_best = None`, `brute_cubes = 39,203` — byte-identical to the
  Attempt 3 / Q34 receipts.
- The landed gamma (9 strings from disk): all 9 D-rejects, all 9 diff masks
  pairwise disjoint — reproduced from the strings alone.
- The n=16 hypergraph recomputed: **31,927 realized masks, 11 minimal,
  nu(16) = 9** (the subset DP) — exactly Q34's banked receipts.
- The landed gamma's 9 masks (the arbiters, string positions):
  {0}, {1}, {5}, {6}, {10}, {13} (6 singletons) + {3,4}, {8,14}, {11,12}
  (3 two-sets).

## §1 THE LIFT AND THE PAD POSITION

- `z17 = z16 + '0' = 10111001110100110`; **f_17(z17) = 1** (L7's carrier
  invariance HELD).
- **The pad position (string pos 16) is NON-contrastive**: f_17(z16++'1')
  = 1 — the banked n=15 lift datum's mechanism replicated (the carrier's
  parse completes within 16 bits; the parse is trailing-bit-blind after a
  complete parse). **|I|(17) = 6**, positions [0, 1, 5, 6, 10, 13] —
  UNCHANGED.

## §2 THE FLIPS (the value-split caveat, measured directly — the refuter FIRES here)

**The pre-registered flip prediction (zero flips, the no-1-bit-symbol
lemma) is REFUTED — banked as data, with the corrected mechanism:**

- **568 zero-pad flips + 262 one-pad flips = 830 flip events over 586
  distinct 16-bit strings** (244 flip on both pads). ALL flips are
  **0 -> 1** (SAT-completions; never 1->0 — the Run 863 flip dichotomy's
  own direction). ALL 586 are in the **parse-incomplete class** (10,059
  strings at 16; 5.8% of it; the 55,477 decodable strings are
  flip-immune — the parse is prefix-deterministic).
- **The TRUE mechanism: the BOUNDARY-SPANNING SYMBOL.** My frozen lemma
  claimed no symbol completes with one bit because the minimum symbol is
  2 bits. WRONG: a symbol can STRADDLE the 16/17 boundary — the pad bit
  is the LAST bit of a completing symbol: `'00'` (false, u[15]+pad) at
  306 flip events, `'010'/'011'` (var, u[14]+u[15]+pad) at 524 — the
  parse was suspended needing exactly one more leaf, and the pad bit
  finished it. Exhaustively verified: every flip completes exactly at
  j = 17; zero flips complete any other way (mech "other" = 0).
- **The blast radius: zero on everything this probe's purpose consumes.**
  The landed gamma: **9/9 points keep f = 0** under the zero pad (none of
  the 9 is in the flip class). All **11 minimal edges survive** (each
  m<<1 still realized; the minimal-edge SET is unchanged, §3). tau = 9,
  nu = 9 (two methods). The NO side holds (13 gates). **568 of the
  31,927 n=16 realized masks DID vanish** (all their realizers flipped
  to accepts) and **31,665 new pad-bit masks appeared** (63,024 total) —
  the hypergraph is NOT monotone under the lift — but every vanished
  mask is non-minimal: the skeleton the packing question lives on is
  untouched.

## §3 THE HYPERGRAPH AT 17 (the same object, one bit wider)

- **63,024 distinct nonempty realized masks** (f(y) = 0, y != z17, over
  all 2^17 strings); **11 minimal masks — UNCHANGED as a set**: the same
  6 singletons + 5 two-sets, embedded (bit b at 17 = bit b−1 at 16). **No
  minimal mask contains the pad position** (predicted 0; measured 0) —
  the mechanism held: every pad-bit mask embeds a realized 16-bit reject
  mask (the same head, zero pad), so it shrinks.
- **Realized singletons: 6** — no {16}: the pad position is not
  contrastive and no one-pad single flip rejects.
- The supply ceiling's structure is REPLICATED: |I| = 6 caps the
  singleton supply; the 5 two-sets carry the same conflict structure
  (three share position 8, two share position 12) capping the harvest at
  3; **nu <= 6 + 3 = 9, attained**.

## §4 THE EXACT NUMBERS AT 17 (two independent methods each)

- **tau(17) = 9 EXACT** (ascending exhaustive subset scan, 88,473 subsets;
  witness positions (bit-indexed) {3,4,6,8,10,11,12,15,16}).
- **nu(17) = 9 EXACT**, two independent methods agreeing: (i) the subset
  DP over all 2^17 available-bit states restricted to minimal masks;
  (ii) an independent pruned DFS maximality search. **The landed gamma,
  embedded, IS a max-packing at 17.**
- **The gate-keyed receipts (keying-invariance carried, re-derived at 17):**
  12 forcedness receipts (every position of every landed structure forced
  by a gate-cheap <= 1-gate single-variable circuit inside the size-8
  budget); the discharge is size-free, unchanged. **The budget instrument
  (cube class): min gate-cost certifying cube = 13 gates (wit = 9); 0
  certifying cubes within 8 gates; 0 within 8 literals — THE GATE-KEYED
  NO SIDE HOLDS AT 17** (identical to n=16: 13 / 0 / 0). The deficit
  measured below is a genuine SUPPLY deficit on a genuine NO instance at
  17 too.

## §5 THE THREE OUTPUTS (the deliverable)

**(a) THE UNIVERSE FLOOR: VANISHES EXACTLY.** floor(17) = max(0, 17 − 17)
= **0**. The demand's arithmetic holds at n = 17: 17 pairwise-disjoint
nonempty structures are HOSTABLE on 17 positions (17 singletons), so the
floor term is exactly zero — not merely <= 0. **The deficit does NOT drop
8 -> 7: the floor's 1 moved to the shortfall side** (the decomposition is
an accounting identity and it balanced exactly: 1+7 -> 0+8).

**(b) THE CARRIER SHORTFALL: GROWS BY EXACTLY 1 (7 -> 8).** The packing
number itself **HOLDS**: nu(16) = nu(17) = 9 — the supply is N-STABLE at
fixed carrier structure (the contrastive count caps the singletons at 6
and the conflict structure caps the harvest at 3, at both widths). The
universe-relative shortfall 16−9 = 7 -> 17−9 = 8 grows by exactly the
universe's growth — the finite-size scaling's FIRST DATUM: **at fixed s,
growing n does not grow the supply; the deficit's total is N-STABLE at 8
and its composition moves wholesale to the carrier side.** Q34's
inheritance item 1 ("at larger n with s fixed the floor vanishes and the
whole deficit becomes carrier-structural") is CONFIRMED at the first step.

**(c) THE SUPPLY CURVE'S SECOND POINT: k(17) = 9 at the gate keying.**
The curve: **(16, 9), (17, 9) — FLAT.** Feeding Q35 directly: the demand
2s+1 = 17 stands unsupplied at both points; the sharp-form demand s+2 = 10
stands at deficit 1 at BOTH points (10 − 9 = 1, unchanged); the NO side
holds at both (13-gate min certifier). **The wall's first two numbers are
the same number: the deficit is carrier-structural, not window-
structural — growing the window does not close it.**

## §6 THE DECOMPOSITION'S EMPIRICAL VERDICT

**THE ARITHMETIC PREDICTION CONFIRMED — with one mechanism sub-lemma
refuted and corrected, exactly as the pre-registration provided for:**

- The pre-registered decomposition prediction had SIX checks. **Five
  confirmed exactly**: the floor vanishes (1 -> 0); the shortfall grows by
  exactly 1 (7 -> 8); nu(17) = 9; tau(17) = 9; no new minimal mask; the
  pad position non-contrastive. **One refuted**: the flips (frozen
  prediction: zero; measured: 830) — the no-1-bit-symbol lemma was wrong;
  the boundary-spanning-symbol mechanism is its correction (§2). The
  refuter's firing banked per its own pre-registration ("each firing
  direction banked as data") — and the fired direction turned out to be
  the one check with zero bearing on the decomposition's outputs: the
  flips landed entirely in the non-minimal bulk.
- **THE VERDICT: the decomposition d = (demand − n) + (n − nu) is
  CONFIRMED as an exact accounting identity across the first finite-size
  step — the floor term vanished exactly where the arithmetic said
  (1 -> 0), the carrier term absorbed it (7 -> 8), and the deficit's
  total stood still at 8.** The empirical content Q35 inherits: the
  deficit is 100% carrier-structural from n = 17 on (at fixed s = 8);
  its mechanism is the supply ceiling |I| + harvest = 6 + 3 = 9, which
  is N-STABLE; the supply curve's first two points are flat.

---

## The refuters (pre-registered / honored)

1. **The decomposition refuter (frozen in Phase 0 BEFORE the run).** Six
   named checks (floor = 0; shortfall +1; nu = 9; tau = 9; zero new
   minimal masks; pad non-contrastive), plus the flip prediction. Five
   held; the flip clause fired and was banked with its mechanism named
   and corrected (§2) — the pre-registration's own provision, honored.
2. **The relabeling refuter (Q34's, carried).** The structures were
   re-derived AT the gate pricing at 17: the 12 forcedness receipts
   (every forcing circuit <= 1 gate <= 8, inside the budget) + the
   size-free discharge. m = nu(17) is a demand-side-independent number;
   the demand 17 was run AS DECLARED (the sharp s+2 arithmetic banked as
   a datum, not adopted).
3. **The packing-exactness refuter.** nu(17) by two independent exact
   methods (the 2^17-state DP and the pruned DFS), pinned between the
   landed 9-packing below and tau = 9 above, plus the structural
   certificate replicated (6 singletons + the 3-of-5 conflict-capped
   harvest). A wrong search cannot move the number.
4. **The NO-side refuter.** 0 certifying cubes within 8 gates at 17
   (min 13). The instance stays a NO instance at the target's pricing;
   the deficit is supply-side all the way down — at both curve points.
5. **The monotonicity refuter (new, small, HONORED as a correction).**
   The working assumption "the realized set only grows under the lift"
   is FALSE: 568 n=16 masks lost all their realizers (flipped to
   accepts) while 31,665 pad-bit masks appeared. Measured and banked
   (§2); the packing skeleton's invariance is what the probe actually
   established, per-mask, not assumed.
6. **The transcription refuter (carried norm).** The tau witnesses in
   this file are BIT-INDEXED (bit b <-> string position n−1−b); the
   on-disk strings and their diff masks are the arbiters. No banked
   receipt depended on a doc column.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. Toy scale:
ONE carrier, ONE instance, ONE +1 step at s = 8 — the supply curve's shape
beyond two points is Q35's object, not settled here. The flip census
covers the 2^16 embedded strings' ±1 pads only; the Run 872b caveat's
18-parse datum is a different instrument's cell and is not re-adjudicated
here — this pass measured ITS OWN lift and found the flips real but
skeleton-inert. The declared 2s+1 demand stands as the test's basis (the
restart rule); the sharp s+2 arithmetic is banked as a datum for the
stack's own adjudication (it narrows the deficit from 8 to 1 at the same
nu, at both curve points). The certifier-side instrument is the cube
class; the general circuit class is carried by the landed size-free
theorems (wit >= tau; wit <= size+1), not by enumeration. No emission was
constructed, no census cell moved, no registration clause was touched —
the pad lever's Run 873b rejection for the v3 registration's purposes
STANDS; this pass only re-priced it for a different purpose and ran.
Prior case for the open supply leaf: Run 873b + Attempt 3 + Q34 (Run 877);
this file adds the curve's second point and the decomposition's first
empirical check. TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main
session stamps). Circle.
