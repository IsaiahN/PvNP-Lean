# Vocabulary bootstrap — proximity pass on the anchored question

Method from Isaiah N, "The Library of Babel: Locating The Book of Books"
(adventuresinml.substack.com, Oct 2 2026, read in full): use known vocabulary
nearest the shape you are grasping; correlate it with commonly recurring new
terms; let the new terms replace the old; narrow the space; steer warmer/colder
against the anchor. This file is that pass, executed.

## 0. Anchor (single question, not the bundle)

"What decision-side object must a lower-bound proof actually produce?"

## 1. Known vocabulary we kept using (stale terms)

price · invariant · rank · padding · flat · spectral · transfer · counting ·
parity · container · barrier · certificate

## 2. Recurring new terms found near them

Recurrence criterion: appeared in at least two independently read sources.

| new term | sources where it recurred |
|---|---|
| meta-complexity / NO-instance construction / C-MCSP | Dagstuhl 25111, Santhanam intro-to-meta-complexity, UvA lecture, MCBLC2025 |
| black-box vs white-box problem | Santhanam, UvA lecture |
| half-Levin reduction | Dagstuhl 25111, GJK ECCC TR26-091, GJK STOC 2027 |
| operational certification task / z-certification | ECCC TR26-206, arXiv 2609.26757 |
| Impagliazzo's five worlds / "rule out Algorithmica" | de Haan lecture 12, Impagliazzo 1995, Quanta 2022, lecture notes |
| hardness magnification | Chen 2019, arXiv 2503.24061, Constructive Separations |
| easy witness technique | UCSD "Unique Properties, Lower bounds & Derandomization", FKMW lineage |

Key equivalences that make these load-bearing:
- "Every NO instance of MCSP corresponds to a circuit lower bound... and
  conversely all circuit lower bounds are encoded into the problem." (Santhanam)
- "Showing DTIME(2^O(n)) does not have circuits of size s(n) is EQUIVALENT to
  efficiently constructing NO instances of MCSP[s∘log]." (Santhanam, UvA)
- "If MCSP[n^{o(1)}] does not have circuits of size N^1.01, then NP ≠ P."
  (magnification)
- "witness encryption for NP ... is equivalent to a half-Levin reduction from NP
  to the Computational Gap Learning problem." (Dagstuhl 25111)
- "Even proving P ≠ NP would only rule out Algorithmica." (lecture notes)

## 3. Replacement (new term actually replaces old one)

| old term | replaced by | why it is cheaper |
|---|---|---|
| lower bound for class C | explicit NO-instance of C-MCSP[s] | existence -> construction task |
| refuter / bad-input finder | operational certification task M^cert | formal object with its own literature |
| reduction | half-Levin reduction | recurring precise form, carries witness info |
| P ≠ NP | rule out Algorithmica / determine the world | splits the conflated question |
| Boolean decision invariant | black-box property of a decision function | new axis; our failed invariants were white-box-like |
| weak bound => strong bound | hardness magnification | named phenomenon with a frontier |

## 4. Steering: warmer / colder against the anchor

- meta-complexity NO-instances: WARMER — turns a lower bound into the construction
  the anchor asks for.
- certification task: WARMER — gives the missing object a precise operational
  definition (accept iff x=z; reject iff f(x)≠f(z)).
- half-Levin: WARMER — recurring, connects WE / learning / MCSP; it is the form
  the conditional-route literature actually uses.
- five worlds: WARMER — re-anchors; "prove P≠NP" was the conflation the article
  warns about.
- hardness magnification: WARMER but conditional — magnifies weak bounds; the
  magnification frontier is where it stops.
- black-box/white-box: WARMER — explains why our invariants failed: they priced
  explicit objects, not input-output behaviour.

## 5. Residual after replacement

Old: "find a decision invariant inside NP, subadditive, non-trivial, bounded by
circuit size, wire-sensitive, non-algebrizing, refuter-yielding, non-natural."
New: "construct, for a decision problem in NP, an explicit NO-instance of a
black-box meta-complexity problem whose operational certification task is hard,
via a half-Levin reduction — sufficient to rule out Algorithmica."

The new description is shorter to state and comes with ready-made machinery.

## 6. Convergence check (article's finish test)

The shape now matches a problem already solved at another scale: explicit NO-
instance construction succeeded inside P/poly (O2P via prefix-truth-table range
avoidance). The remaining gap is lifting that construction to a decision class
in NP — a single residual, not a bundle of five.

Verdict: vocabulary bootstrapping changed the question. It did not answer it.
That is the article's mechanism working as described: each new term narrowed the
space and deepened the description. Recorded.
