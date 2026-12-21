# WATSON loop combinedclock_01 - combined clocks kappa(code,input): spectra and padding derivations

QUESTION: For combined clocks depending on both code size s and
input x, namely (s+x+1)^2, (s+x)^2, s*(x+1), s+2x and 2s+x, do
empty-oracle and oracle spectra coincide above an explicit bound
B0 (pump padding saturates, A4 holds in the tail, small-clock
gaps are finite and bounded-violators compatible), or do gap
points persist at arbitrarily large clock values (family plus
obstruction to bounded-violator Qb at that clock)?
Effect terms: saturation would demote A4 for that clock class and
leave only finite false sets for a candidate Qb. Persistence
would kill every bounded-violator candidate at that clock, since
the false set would have to contain arbitrarily large costs.
Squaring the natural clock (item1_14, gap (3,2) at s+x+1) is the
test case: does more fuel per (s,x) pair kill the clock-3-type
gap, or do oracle prec/rfind gadgets grow with the fuel too?
All five clocks above were tested (three were required);
size+input+1 itself is used only as the item1_14 basepoint. The
candidate-invention room's file was not touched or duplicated;
this loop is attainability in general only.

DOMAIN CENSUS (per object, never averaged):
- D1 pump derivations: actors pumpCode q' (size 2q'+1) at solved
  inputs, pair-of-queries at odd sizes >= 3; currency empty
  attainment at compound clock values; anchors
  `sq1_pump_range`, `sq0_pump_range`, `prod_pump_range`,
  `prod_pump_range_odd`, `lins2x_pump_range`,
  `lin2sx_pump_range`, `empty_pump_at`,
  `tmCost_pair_query_query` (kernel trio).
- D2 small-clock spectra: actors generated tables codesUpTo n
  (n = 2,3,4,5,6) at clock-determined inputs, completeness via
  `mem_codesUpTo_self` plus monotonicity `mem_codesUpTo_mono`;
  currency empty-unattainability at single gap points; anchors
  `sq1K9_table` through `sq1K49_table`, `sq0K4_table`,
  `prodK4_table`, `prodK5_table`, `lins2xK4_table`,
  `lin2sxK4_table` (kernel decide at sq0K4, disclosed
  native_decide elsewhere; see WORLD).
- D3 oracle witnesses: actors rfind' query (size 2), rfind'
  (prec query query) (size 4), rfind' (prec (rfind' query)
  query) (size 5), rfind' (pair query query) (size 4),
  pair (rfind' query) (rfind' query) (size 5), rfind' (comp
  right (rfind' query)) (size 5); currency oracle-attained
  query counts at the same clock values; anchors
  `sq1K9_oracle` .. `sq1K49_oracle` (kernel decide, except
  sq1K49_oracle disclosed native_decide), `prodK4_oracle`,
  `prodK5_oracle`.
- D4 compiled python replica probe (evidence grade only, this
  loop): actors exact-size code lists sizes <= 6, smart masks
  (delta masks, square masks, random masks seed 7), empty and
  oracle spectra at K <= 49 for the squared clocks and K <= 25
  for the rest; currency gap growth and candidate empty bounds.
  Not a Lean theorem; values quoted below are labelled PL replica.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-17. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateAttainShadow.lean` (read this loop, READ ONLY
  as instructed): pump lemmas, `attainable_sizeClock_small`
  (item1_13), clock-3 completeness and gap (item1_14), spectrum
  native chunks. Prediction: completeness lifts finite tables
  to all codes at bounded clock values, and pump plus input
  slack solves each combined clock equation in a q' range.
  Corroborated by D1/D2 anchors above (machinery replayed into
  CombinedClockShadow.lean with attribution, not imported).
- `lean/SaturationShadow.lean` (read this loop, saturation
  room's untracked file, not imported): monotonicity proof for
  codesUpTo, clock-grade attainability vocabulary. Prediction:
  the same vocabulary gives per-clock not-attainable statements
  from single gap points. Corroborated.
- Compiled probes this loop: Lean #eval witness confirmations
  (mask 18 at (16,3), delta-at-0 at (36,7), delta-at-4 search at
  K=49) and the python replica (D4). Values used below:
  sq1 K=49 empty spectrum exactly {0,1,2,3,4,5} over all codes
  of size <= 6 (PL replica, exhaustive over representations);
  oracle smart-mask spectrum at K=49 reaches 37 (PL replica,
  400 random masks plus structured masks, lower bound only);
  empty-bound candidates q <= s*(x+1) and
  q <= s+x+2*floor(sqrt(x+1))+2 held with no violations over
  all codes of size <= 5, x <= 64, fuel 200 at the empty oracle
  (PL replica; unproven in general, see VERDICT).
- Kernel decide status: `sq0K4_table` kernel decide (standard
  trio, propext only in #print axioms). Kernel decide failed to
  reduce at sq1K9_table (fuel 9, stuck on an rfind' code term,
  observed this loop) and at sq1K49_oracle (fuel 49 prec/rfind'
  recursion); those, and the size>=3 tables, are native_decide
  with axiom Lean.ofReduceBool, disclosed in the Lean file
  header, per-theorem comments, this record, and #print axioms.
  sq1K16_oracle uses decide +kernel (standard trio).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per clock, scoped; endpoints are DERIVED-ABOVE-B0 /
GAP-PERSISTS / UNKNOWN as defined in the task):
- clockSq1 kappa=(s+x+1)^2: UNKNOWN (persistence conjectured,
  not proved). Pump derivation (kernel): every q' with
  2q'+2 <= k is empty-attained at K=k^2 (`sq1_pump_range`).
  Gap points PROVED (empty-unattainable over all codes, oracle
  witness kernel/native as above): (9,2), (16,3), (25,4),
  (36,7), (49,7); hence not AttainableBreakingClock
  (`clockSq1_not_attainable`, from (9,2)). The clock-3 gap is
  NOT killed by squaring: at K=9 the representations are again
  sizes <= 2 and delta-at-0 rfind' query attains 2 over the
  empty maximum 1, and the proven gap query counts grow
  (2,3,4,7,7 at k=3..7) while the pump range covers only
  q' <= (k-2)/2. PL replica at K=49 (empty exactly {0..5},
  oracle smart to 37) supports growth, but no Lean family with
  a proved empty upper bound is claimed: GAP-PERSISTS would
  need an empty-bound lemma (candidates in WORLD) bounding
  every representation at K=k^2 below a designed-mask oracle
  gadget family, or a symbolic saturation computation per
  representation. Named experiment: prove or refute
  q_empty(c,x) <= s+x+2*floor(sqrt(x+1))+2 for all codes
  (checked sizes <= 5 here), then the designed-mask rfind'/prec
  family at K=k^2, k=8,9 (empty tables codesUpTo 7,8 are the
  finite check). Bounded-violator status open at this clock.
- clockSq0 kappa=(s+x)^2: UNKNOWN. Pump derivation (kernel):
  every q' with 2q'+1 <= k at K=k^2 (`sq0_pump_range`). Gap
  point PROVED: (4,2) over sizes <= 2, delta-at-0 witness;
  not AttainableBreakingClock (`clockSq0_not_attainable`).
  PL replica: K=9 spectra coincide on tested points
  (empty {0,1,2}, oracle smart {0,1,2}); K=16 empty exact
  {0,1,2,3} (sizes <= 4) with oracle smart gaps from 4.
  Same named experiment as clockSq1 (empty-bound lemma plus
  K=25,36 tables). Finite-gap (DERIVED-ABOVE-B0) status open.
- clockProd kappa=s*(x+1): UNKNOWN. Pump derivations
  (kernel): q' empty-attained whenever (2q'+1) divides K
  (`prod_pump_range`), and at every odd K (in particular prime
  K) for all 2q'+1 <= K by padding the pump to size exactly K
  at input 0 (`prod_pump_range_odd`); so at prime K the empty
  spectrum contains the full pump interval [0,(K-1)/2].
  Gap points PROVED: (4,4) and (5,4), delta-at-0 witnesses
  rfind'(pair query query) and pair (rfind' query)
  (rfind' query); not AttainableBreakingClock
  (`clockProd_not_attainable`). PL replica (empty side
  incomplete beyond size 5, evidence grade only): smart-mask
  gaps reappear at composite K <= 24, none at prime K <= 23
  tested. Squaring-vs-product comparison: at odd/prime K the
  pure-size representation (K,0) is always available and pump
  capacity is linear in K, unlike the squared clocks; whether
  prec towers at (K,0) exceed the pump interval from the empty
  side while oracle gadgets exceed it from above is the named
  experiment (empty-bound lemma at x=0 plus prime-K gap search
  at K=29,31 via codesUpTo tables, sizes <= K infeasible in
  general, so a bound lemma is required, not bigger tables).
- clockLinS2X kappa=s+2x: UNKNOWN. Pump derivation (kernel):
  q' at every K=2q'+1+2t (`lins2x_pump_range`). Gap point
  PROVED: (4,4), same delta-at-0 witness at representation
  (4,0); not AttainableBreakingClock
  (`clockLinS2X_not_attainable`). Input padding is expensive
  at this clock (each input step costs 2), so representations
  at fixed K have x <= K/2; prec empty pumps at large x are
  the plausible saturators. Named experiment: empty-bound
  lemma as for clockSq1, specialised to representations
  s+2x=K, plus K=8,10 tables (sizes <= 8,4 resp.).
- clockLin2SX kappa=2s+x: UNKNOWN. Pump derivation (kernel):
  q' at every K=4q'+2+t, all K >= 4q'+2 with no parity
  constraint (`lin2sx_pump_range`). Gap point PROVED: (4,2)
  over sizes <= 2, delta-at-0 witness; not
  AttainableBreakingClock (`clockLin2SX_not_attainable`).
  Code padding is expensive here (each size step costs 2), so
  pump capacity q' <= (K-2)/4 is the weakest linear range;
  PL replica shows smart-mask gaps at most K <= 25 tested
  (empty side incomplete beyond size 5). Named experiment:
  empty-bound lemma plus oracle-gadget growth at
  representations (s,x) with 2s+x=K, s small, x large.
- Cross-clock answer to the brief's comparison question:
  squaring the natural clock PRESERVES and amplifies the
  clock-3-type gap at every proved point (K=9 is the same
  size<=2 phenomenon with fuel 9; gaps then grow with k
  because oracle rfind'/prec gadgets use the larger fuel for
  more iterations while representations keep s+x=k small).
  Product and linear clocks have a pure-size or large-input
  representation at every K, giving linear-in-K pump capacity;
  no gap point above K=5 is proved there, and saturation above
  an explicit bound remains open for want of an oracle-side
  upper bound (equivalently an empty-side saturation lemma).
  No clock earns DERIVED-ABOVE-B0 in full and none earns
  GAP-PERSISTS with a proved family; B0 values proved here are
  exactly the pump ranges stated per clock above. Finite gap
  points (9,2),(16,3),(25,4),(36,7),(49,7) at clockSq1 and
  (4,2),(4,4),(5,4) at the other clocks are
  bounded-violators-compatible as finite sets; whether the
  false set at any clock is finite is the open question.
Shadow: `lake env lean CombinedClockShadow.lean` EXIT=0,
0 sorryAx; native spectrum chunks and sq1K49_oracle carry the
disclosed Lean.ofReduceBool axiom, all other new theorems are
kernel standard trio (see #print axioms in the file).
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound. Docs and ledger not
updated this loop (follow-up only).

Closures searched: pump ranges for all five clocks (kernel),
gap spectra at clockSq1 K=9,16,25,36,49, clockSq0 K=4,
clockProd K=4,5, clockLinS2X K=4, clockLin2SX K=4 (Lean,
complete over all codes at those clock values), PL replica
spectra K<=49 squared / K<=25 others and empty-bound probes.
Not searched: Lean tables at clockSq1 K>=64, clockSq0 K>=9
gaps, prime-K prod gaps, any general empty-bound proof.
