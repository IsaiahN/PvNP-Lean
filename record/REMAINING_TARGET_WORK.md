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
have fatal gaps, recorded as refuted imports.

## 3. Proximity on the target itself

Stale term: "construct hard truth tables in NP." Recurring new term: **operational
certification task** (accept iff x=z, reject iff f(x)≠f(z)), with
M^cert(f) ≤ M(f) — certification is easier than computing, so a certification
lower bound implies a circuit lower bound. This gives a warmer formulation:
prove a large-circuit bound for a *certification task* of an NP language.

But the task's domain {z} ∪ {y : f(y)≠f(z)} is coNP-shaped, so this is not yet
an NP construction. Warmer/colder: warmer than "price/invariant"; not yet enough.

## 4. Concrete next step (not executed here)

Test whether a half-Levin reduction from SAT to the certification task can be
made input-dependent (non-oblivious) while keeping the witness NP-verifiable:
given (φ,w) with w a satisfying assignment, output (z,x) for a certification
instance whose NO-side is witnessed by w. If this works, it places the NO
construction in NP and yields NP fixed-polynomial lower bounds. The obstacle to
watch: witness extraction for the NO side is exactly what half-Levin withholds.

Status: target sharpened, five imports evaluated, two refuted, one concrete
experiment specified. No proof produced.
