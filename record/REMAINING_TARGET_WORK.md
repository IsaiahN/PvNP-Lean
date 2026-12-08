# Work on the remaining target

Target (from VOCAB_BOOTSTRAP.md): construct, for a decision problem in NP, an
explicit NO-instance of a black-box meta-complexity problem whose operational
certification task is hard, via a half-Levin reduction — sufficient to rule out
Algorithmica. Equivalent concrete form: lift the O2P construction into an NP
decision class (NP fixed-polynomial lower bounds).

## 1. The exact obstruction, located

Known equivalence (Santhanam lecture, UvA lecture): DTIME(2^O(n)) lacking size
s(n) circuits ⇔ poly-time (given 1^N) construction of NO instances of
MCSP[s∘log] of size N=2^n. So the construction machinery exists — in EXP.

The O2P result (arXiv 2510.15268) gets an explicit hard truth table into O2P by
solving Range Avoidance on the *prefix* truth-table generator PTT_{n,s}; the
algorithm is S2P and oblivious to x. That is why the language lands in O2P ⊆
P/poly, not NP.

Why the lift fails: an NO instance of MCSP says "no small circuit produces this
table" — a ∀ over circuits, i.e. coNP-shaped. O2P/S2P can express it; NP cannot
without a collapse. The input-oblivious witness is exactly what substitutes for
the missing ∀, and it lives in P/poly. Removing obliviousness while keeping the
witness NP-verifiable is the whole gap.

Consequence: a genuine NP construction would give NP ⊄ SIZE[n^k] for all k,
hence NP ⊄ P/poly, hence P ≠ NP. It is not a detour — it is the target.

## 2. Proximity evaluation of five newly surfaced proof types

Recurrence/source check performed; verdicts are about whether the item can be
used as an import for this target, not about its general interest.

| item | claim | verdict for this target |
|---|---|---|
| arXiv 2603.22211, "Topological Collapse" | P=NP ⇒ #P=FP via second Betti number β2; "exhaustive dichotomy" | **REFUTED AS AN IMPORT.** Lemma 3.1 assumes every function g(F) is either local or #P-hard; it need not be a homotopy invariant at all. The dichotomy is invalid. It would overturn our item-3 refutation if sound; it is not. Item 3 stands. |
| arXiv 2510.17829, "Homological Separation" | claims first rigorous P≠NP proof, Lean-verified | **NOT IMPORTED.** Theorem 4.8(2) is conditional on P≠NP already; Theorem 6.1 assumes L∈P gives a contractible chain complex — the crux begs the question. Not ground-certified by us. |
| arXiv 2511.21738, "Incompressibility of Truth" | explicit exponential circuit family from Chaitin Ω bits | **REFUTED AS AN IMPORT.** The truth-table bits are bits of Ω_U, which are uncomputable; the family is not an explicit computable family. Shannon/Lupanov are re-derived, not surpassed; the P≠NP "Conjecture 3.2" is asserted, not proved. |
| arXiv 2601.09702, "Diagonalization Without Relativization" | "semi-relativization" evades all three barriers | **NOT IMPORTED.** Claims the polynomial acceptance problem is "undecidable in polynomial time yet verifiable" and reduces it to CIRCUIT-SAT/3-SAT; the R/RE-to-P/NP analogy is not justified. Full proof not established. |
| arXiv 2512.10075, "Concentration under Diffeomorphism Groups" | universal concentration covariance under coordinate change ψ; optimal ψ via Fisher-Rao geometry | **REAL BUT NOT A CERTIFICATION CHANNEL.** This is the universal deviation framework the user intuited. It transfers *concentration*, not ground-certification, and lives in statistics. Resonance: choosing vocabulary/coordinates to minimise a bound is exactly the bootstrap step — but it does not lift NO-instances into NP. |

Net: the corpus did contain new proof types; none of the ones surfaced carries
certification across the Boolean seam. The two that would settle the matter
have fatal gaps, recorded as refuted imports. No new proof types have surfaced
since this table was compiled that change a verdict; the standing re-sweep
lives on the watchables page (run 859).

## 3. What the record added since this document was written (runs 810–859)

(a) THE MEASURE HUNT WENT COMPUTATIONAL (the record's BST over candidate
invariants, 2026-11-26, with the corrected verdicts): the candidate measure mu
for the target must satisfy (i) subadditivity under disjoint AND/XOR,
(ii) non-multiplicativity, (iii) non-triviality on the clause sum (rank > 1),
(iv) bounded by circuit size. Executed verdicts: anf_mono EXCLUDED (40/40
violations), fourier_l1 EXCLUDED (up to 40/40), deg survives but deg(clause)
is too small to matter, comm_rank SURVIVES AND GROWS on the clause sums
(corrected values 2, 4, 6 for (k,ell) = (2,1), (2,2), (3,1); the earlier
"dies at node 2" claim RETRACTED — the construction had packed edge-string
values into input bit positions; the hand check caught it, the record's fifth
self-caught error). log_comm_rank survives with a needed nonzero correction
term. Pending: node 2 — the survivor must carry wire structure, and
comm_rank is NOT a product-of-wires tensor — and node 3, it must land in NP
decision, not oplus-P. The only known objects with the required property are
the star-convexity/spectral prices (log phi = sum of wire lengths), and they
are NON-EXPLICIT. The open mint: an explicit mu with wire geometry,
subadditive, non-multiplicative, non-rank, size-bounded.

(b) THE CORPUS VERDICTS (runs 807–838), each bearing on the target's
neighborhood: Q7 — the antichecker IS the cover-number certificate:
cover(A_s) = s+1, TIGHT, the exact minimum consistent-DNF sizes computed.
Q2 — the size bound is N-driven (|A| = (s+1) + |OFF|), the flicker is
NON-MONOTONE (the pre-registered density-threshold refuter fired twice: the
regime flips BACK to integral at higher density), the n=16 floor corrected to
>=25 with provenance stated. Q5/Q6 — the lifts preserve KILLS at all widths
9–16 for F-free sources; the n-uniform lift exists for s <= 5; s >= 6 open
with the missing object NAMED: alpha(n,s). Q8/Q9 — both Kind 2: the
switching-lemma import is out of closure at toy scale; the
Sipser–Stockmeyer port is blocked at the toy's language (every decodable
2-variable function has min-DNF <= 2, so the hierarchical construction cannot
even be stated; the language extension named and priced). Consistent with
section 2's import logic: the field's machinery does not carry certification
across the Boolean seam at any scale we can test.

(c) THE STRONGEST OPS-CELL DATUM BANKED (Campaign B): the F-free s<=8 family
(B-core), the explicit kernel-certified antichecker collection; O5 banked
empty-and-stronger (the 3+-point replacement search came back empty — the
stronger outcome, priced).

(d) THE GROWTH LAW MEASURED (run 859): the min-DNF curve at toy scale —
(7,3), (8,6), (10,13) CERT; >=28/>=33/>=25 floors at n=12/14/16; the doubling
ratio 2.167; the log-fit base 1.607 (R2 = 0.975); the quadratic through the
certified points UNDERPREDICTS both comparable LB cells (+6.67, +2.00) — the
polynomial-plateau signature has the WRONG SIGN everywhere it is measurable.
Verdict at toy scale: the WITNESS side strengthens, the alarm QUIET. Three
numeric alarms pre-registered per future n (the poly-residual <= 0; the
doubling-decay < 1.2 at two fully-laddered windows; the ladder-stall).

(e) THE E-SIDE PREMISE NO LONGER THE BOTTLENECK (run 857): the E-hardness
scale-chain landed at all three windows via the geometry route
(PremiseEHardScale, four HardSide instances at n=12 s=9/10, n=14 s=32, n=16
s=19; zero sorries). All four targets stand at NAME + TOY ARTIFACT; none
discharged — but none of the four is now the rate-limiter for the
conditional chain's toy rehearsal.

## 4. Proximity on the target itself (updated)

Stale term: "construct hard truth tables in NP." Current term: **operational
certification task** (accept iff x=z, reject iff f(x)≠f(z)), with
M^cert(f) <= M(f) — certification is easier than computing, so a certification
lower bound implies a circuit lower bound. The warmer formulation stands:
prove a large-circuit bound for a *certification task* of an NP language.

The task's domain {z} ∪ {y : f(y)≠f(z)} remains coNP-shaped — the §1
obstruction unchanged. What changed since the last draft: the warmer/colder
dial now has COMPUTED readings on the invariant route (the BST survivors and
their kill-data, §3a), where before it had only descriptions.

## 5. Concrete next steps (ordered)

1. THE EXPERIMENT (unchanged, still the one that matters): the input-dependent
   half-Levin reduction from SAT — given (phi, w) with w a satisfying
   assignment, output (z, x) for a certification instance whose NO-side is
   witnessed by w. If the witness extraction works, the NO construction lands
   in NP and NP fixed-polynomial lower bounds follow. The obstacle to watch
   is named: witness extraction for the NO side is exactly what half-Levin
   withholds.
2. THE EXPLICIT MEASURE: force the surviving invariants through node 2 (wire
   structure) and node 3 (NP decision). comm_rank is explicit and GROWS on
   the target; the test is whether a wire-geometric correction turns it into
   a size-bounded measure. This is the price/invariant route of the earlier
   draft — now with computed kill-data instead of a mood.
3. ALPHA(N,S)'S MECHANISM: Campaign 2's C output (the 1/3-denominator
   refinement) against the five structural facts + the growth-law curve +
   both flicker crossings. Any candidate closed form must reproduce every
   banked cell or die; the survivor is the uniform-in-(n,s) generator
   conjecture's content.
4. THE S1_2 EXTENSION (O2): the implication-introduction extension + the full
   mass-argument tree — the print chain's toy completion, gated on
   Campaign 2's report.

Status: target unchanged and still sharp; the measure hunt now has computed
survivors with named pending nodes; four new constraint surfaces banked; one
experiment specified, its obstacle named twice. No proof produced. NO P VS NP
CLAIM. Circle.
