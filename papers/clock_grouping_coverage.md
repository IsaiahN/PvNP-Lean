# Clock grouping, full coverage, and minimum combinations

Synthesis record (no new kernel work). Banks the cross-clock grouping
identified after combinedclock_01 + minfuel_01 + richness_01 +
codeclock_01, and analyses whether the five groups give full coverage
of clock space, and what a minimum covering set of representatives is.
All verdicts cited to landed loop records; conjectures labelled.

## The five groups (by gap mechanism)

G1. Code-only clocks: size, 2^size, size^2, Godel code-number, midClock.
    Mechanism: fiber separation. Attainability verdict is a theorem for
    the whole class: breaking attainability iff not separated
    (codeclock_01: attainableBreaking_iff_not_separated), full
    attainability iff spectrum-rich (spectrumRich_iff_attainable).
    Gaps: (4,4) size, (16,4) powers (saturation_01, correcting
    item1_13's empty spectrum), branchCode under Godel clock.

G2. Linear combined clocks: s+x+1 (natural), s+2x, 2s+x.
    Mechanism: empty queries bounded by code structure (~2q+1 <= size
    pump range), oracle rfind'/prec gadgets steer by mask. Gaps:
    (3,2) natural, (4,4) s+2x, (4,2) 2s+x. N2 candidate-complete here.

G3. Polynomial combined clocks: (s+x+1)^2, (s+x)^2, s*(x+1).
    Mechanism: G2 rescaled/amplified. Squaring maps natural gaps
    (3,2)->(9,2), (4,3)->(16,3), (5,4)->(25,4); (36,7), (49,7) follow
    the pattern (oracle reach 37 at K=49 vs empty max 5). s*(x+1)
    shares (4,4) with G1/G2 only because all clocks equal 4 at the
    size-4/input-0 witness. Monotone rescaling of the bits coordinate
    preserves attainability status; G3 is G2 relabelled where the
    clock is a function of the linear clock alone, genuinely new only
    for product-type clocks depending on the (size,input) split.

G4. No-gap clocks: constant, input-only (witness class), TM2 steps,
    minimal-fuel. Attainability derived in each (item1_09 input,
    tm2slot_01 scoped + full empty, minfuel_01 attainableMin_derived);
    RichPad holds for constant and input x+2 / witness clocks
    (richness_01). Minimal-fuel additionally ill-formed for checkers
    (no_kminChecker, halting_problem).

G5. Evaluator-consumed clocks (singleton mechanism): oracle answers
    change executed nodes, not just query targets. Gap (4,16);
    loop-code families under test (consumed room, running).

## Does the five-group enumeration cover all clocks?

By bits-coordinate source, every clock is one of:
 (a) allotted by formula from (code, input): constant / input-only /
     code-only / both = G4-part, G1, G2, G3 — a partition of all
     functions kappa : OCode x Nat -> Nat by dependence.
 (b) measured from execution: consumed (G5), TM2 steps-to-halt (G4),
     minimal fuel (G4, ill-formed for checkers). These are functions
     of the run, not of (code,input) alone; TM2SlotShadow Task A shows
     queries project exactly while bits carry the allotted/consumed
     correction, so (b) is not reducible to (a).
Within (a), dependence type alone does not fix the verdict: code-only
is now decided generically by separation (G1 closed as a class);
input-only is decided for witness clocks, degenerate input clocks
(e.g. B(x)=x guard-vacuity noted item1_09) not all classified;
both-dependence is NOT uniform (linear: gaps at small clocks, general
status per-clock UNKNOWN pending empty-bound/saturation lemmas,
combinedclock_01; a pump-rich both-clock is not ruled out).
Conclusion: the five groups cover clock space by source/dependence,
but full coverage of verdicts exists only where a class-generic
theorem exists: G1 (separation iff), G4 (four separate derivations),
constant (unconditional). Not yet: both-dependence in general,
input-only degenerate cases, G5 candidate-scale (running).

## Minimum combinations for full coverage

A minimum covering set must contain, per independent mechanism:
 1. constant (fuel 0 separate case; >=1 by RichPad_const) — necessary,
    no other representative settles it.
 2. input-only generic (witness theorem) — one generic result covers
    the class modulo degenerate exceptions to be enumerated.
 3. code-only generic (separation iff) — theorem, not a representative;
    subsumes size/powers/Godel/midClock. No finite representative set
    substitutes for it (separation is per-clock).
 4. linear both (natural s+x+1) — representative for sum-type clocks;
    weighted sums s+2x, 2s+x tested same verdict shape, plausibly same
    slot (conjecture: attainability for weighted sums depends only on
    positivity of weights — unproved).
 5. product both (s*(x+1)) — not a function of the sum, so not covered
    by 4; minimum set needs it separately unless a both-generic
    richness characterization (richness_01 RichPad, refuted for
    natural/size/2^size; satisfaction open for product-type) closes
    the both class wholesale.
 6. consumed (execution-oracle-sensitive) — singleton mechanism.
 7. TM2 steps — execution but oracle-insensitive padding; separate
    representative (pump derivation is TM2-specific).
Minimal candidate set: {constant, input-generic, code-separation,
linear-both, product-both, consumed, TM2-steps} — seven slots, of
which three are already generic theorems (1,2,3), two are derived
classes (7, plus minfuel excluded at 6's border), and the genuinely
open minimum-combination question is whether 4+5 collapse into one
both-generic characterization via RichPad-style conditions.
If they do, minimum = 6 mechanisms; if product-type clocks differ
from sum-type on attainability, minimum = 7 as listed. That collapse
question is the precise remaining coverage experiment, on top of the
per-clock empty-bound lemmas (combinedclock_01) and consumed-clock scale
tests (consumed room).

## Shared-gap note

Exact shared points ((4,4) in G1/G2/G3, (4,2) in G2, (16,4) in G1
powers) are coincidences of clock arithmetic at one small witness
plus, for (s+x+1)^2, rescaling of G2 points. They do not imply class
identity. The transferable content is mechanism-level: mask-steered
query gadgets vs structure-bounded empty queries (G1-G3), execution
divergence (G5), padding independence (G4).

No filler claimed; no P=NP/P!=NP claim; no circuit lower bound.
