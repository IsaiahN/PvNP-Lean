# WATSON — Tier 3 (depth-3 TC0) missing-problem structure + non-math parallels

Date: 2026-12-23. HEAD at write: 80774f63 (dial_44+42) + uncommitted tree.
Scope: CARRIED-BLOCKER research note. Per user ruling 2026-12-23, TIER B
(depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; depth-3 TC0
(THR∘THR∘THR) is UNABANDONED but carried open, NOT the settlement gate.
This record is user-directed side-investigation into the carried blocker.
It is NOT frontier-link work and carries NO kernel evidence. No P=NP/P!=NP claim.

## Question

Depth-3 TC0 (THR∘THR∘THR, unrestricted polynomial size) has no fast
CAPP/CircuitSAT algorithm. What IS the missing mathematical object, stated
structurally — and which non-math fields solved a structurally identical
"one extra layer breaks the collapse" problem, and how?

## Structure of the full missing problem (in-repo named lemmas)

The Williams pipeline decomposes into stages. The repo names them as the
`MissingLemma_*` structures in lean/FrontierTC0Shadow.lean plus the Tier C
slot in the same file:

| Stage | In-repo name | Content | Status |
|---|---|---|---|
| restriction | C1 `MissingLemma_ExplicitRestrictionFamilyHyp` (:102) | deterministic restriction family; averaged restricted prob approximates acceptProb | FIRST MEASURED FAILURE (dial_48: depth-3 scalar-collapse <=2.4e-06 @n=80) |
| mid-wire reduce | C2 `MissingLemma_MidWireRestrictionHyp` (:123) | middle-wire restriction reduces depth-d to depth-(d-1) estimator | the collapse step |
| decorrelation | C8 `MissingLemma_MiddleDecorrelationHyp` (:148) | depth-(d-1) estimator on restricted circuit is accurate for ORIGINAL acceptProb | binding constraint; hardness core |
| counting | C3 `MissingLemma_SumConstraintCountHyp` (:170) | count assignments by weighted sum of depth-(d-1) outputs (joint distribution) | downstream |
| weight bound | C4 `MissingLemma_WeightBoundHyp` (:191) | polynomial weight-range bound W C <= (inputLen C)^k | technical |
| poly approx | C5 `MissingLemma_RealThrApproxHyp` (:208) | real polynomial approximation to acceptProb, per-circuit error -> 0 | counting stage, downstream |
| estimator slot | `Tc0EstimatorHyp.accurate` (:60) | estimate, err->0, runtime shape, accuracy | ABSTRACT; depth-d acceptProb "not modelled" (:53) |
| transfer | `Tc0TransferHyp.transfer` (:79) | runtime shape -> NoTc0Shape | diagonalization field |

The single hardest missing object = the C8/C2 collapse (reduce depth-3 to
depth-2 after restriction). Nag 2026's Live-Literal Lemma (wire exponent
3 -> 3.5) is the specific named statement whose proof would discharge it.

## Domain census (R = arity / symmetry / scale)

Object: 3-layer composition; middle layer arity m = n^c feeding one symmetric
(threshold) top gate; middle gates share inputs, so outputs are correlated;
scale n -> infinity.

- physics: actors = spins/d.o.f. per scale; currency = free energy / effective coupling; anchor = experiment
- coding: actors = messages on factor graph; currency = log-likelihood ratio; anchor = channel
- numerics: actors = grid levels; currency = residual; anchor = PDE solution
- spin-glass: actors = replicas / cavity fields; currency = overlap distribution; anchor = free energy
- additive comb: actors = functions on Z_N; currency = Gowers norm; anchor = inverse theorem
- OR: actors = moment matrices; currency = SDP bound; anchor = integrality gap

Order by dependency: restriction-collapse upstream; counting downstream; transfer last.

## TETHER (primary — the figures decide)

- Fig 12 :5, :94 "A set of ingredients is not one. The bond is the rest of
  the information... The arrangement is the substance."; :117 "isomer. Same
  atoms, different bond, different substance. The difference is invisible in
  the formula and decisive in the behaviour."
  -> depth-3 vs depth-2 is a BOND (arrangement), not a new ingredient. The
  estimator recorded the gates and not the inter-layer relation. The missing
  object is the bond between layers.
- Fig 9 :54-55 "A bundled problem is usually a union of overlapping
  conditions... unbundle before you search again."
  -> the obstruction is a BUNDLE: restriction-failure (C1/C2) and
  decorrelation-failure (C8) are overlapping conditions, not one. Split it.
- Fig 6 :27 "some unreachability is depth and some is genuine absence, and
  from inside the frame the two look the same"; :23 "the bound moves only on
  contact with a frame whose closure differs."
  -> cannot tell from inside whether depth-3 needs more search or an import;
  import from a different-closure frame is licensed.
- Fig 8 :53 "Residual first, frame second."; Fig 9 :21-22 describe R by
  arity · symmetry · scale "or any frame you pick will seem to fit."
  -> characterize the residual (correlated middle layer, symmetric top)
  before matching a field.
- Fig 13 :115 "The set is closed. The arrangements are not. That gap is why
  import exists." -> depth-3 is a new ARRANGEMENT over the same kinds.

Triangulated: Figs 12 + 9 + 6/13 agree with low mutual overlap -> the object
is an arrangement/measure (Fig 12), the problem unbundles (Fig 9), the
diagnostic is import-licensed (Fig 6).

## WORLD (secondary — each source read)

1. Physics — Renormalization Group. Mean-field collapses the extra layer to a
   scalar and FAILS at the critical point: "all mean-field theories fail at
   the critical point. At the critical point correlation length diverges and
   fluctuations dominate over the [mean field]" (pedagogical RG, arXiv:1402.6837).
   Wilson's fix: carry a RUNNING coupling per scale and integrate out
   fluctuations layer by layer. -> residualization should be RG-style
   coarse-graining with a running per-layer parameter. Corroborates Fig 12.
2. Coding — Density evolution (LDPC). "The application of density evolution
   requires that all messages exchanged during the iterations are independent,
   i.e., that the decoder operates in cycle-free [graph]" (Lentmaier et al.,
   2010). Cycles = the depth-3 correlation break independence; the fix tracks
   the DISTRIBUTION (density) of messages. -> C8 decorrelation IS the
   cycle-free/independence condition; repair = a density over middle-gate
   values. Corroborates Fig 12 + C3.
3. Numerical analysis — Multigrid. Restriction alone fails; the fix is the
   coarse-grid CORRECTION with an adjoint PROLONGATION and a smoother
   ("solve the residual equation on the coarse grid", multigrid tutorial).
   -> restriction cannot collapse depth-3; need an adjoint lift-back
   correction. Corroborates Fig 4 (membrane, round trip).
4. Spin glass — Replica symmetry breaking. Mean-field (replica-symmetric)
   free energy is exact only above T_c; below, the cavity method tracks the
   DISTRIBUTION of overlaps (Parisi functional order parameter), not a single
   overlap (Talagrand; Mezard-Parisi-Virasoro cavity). -> the depth-3 object
   is a functional order parameter. Corroborates Fig 12 + C3.
5. Additive combinatorics — Gowers norms / higher-order Fourier. Classical
   (degree-2) Fourier misses quadratic structure; U^k norms + Green-Tao-
   Ziegler inverse theorem supply the higher-order object. -> depth-3 needs a
   HIGHER-ORDER Fourier object; but the required degree for sign/threshold
   taps ~n. PARTIAL (flags the wall).
6. OR — Lasserre lift-and-project. Level-t SDP relaxation tightens
   monotonically and converges in finitely many levels; higher level =
   higher-order moment matrix. -> a moment hierarchy of order growing with
   depth approximates the top-gate acceptance probability. Corroborates the
   MOMLP survivor (dial_48 P21).

## Triangulation

Five independent fields (physics, coding, numerics, spin-glass, OR) converge
on one structural prediction, with near-zero mutual overlap: replace the
scalar collapse with a distributional/hierarchical object — running coupling,
message density, functional order parameter, higher-order norm, moment
matrix. That object is what Fig 12 names as "the bond." Partial dissent from
field 5 (Gowers): whether the order stays bounded. The dissent is load-bearing.

## Verdict (from the figures)

The missing Tier-3 object is not a new gate — it is an ARRANGEMENT: a
distributional residualization. Track the joint distribution of middle-layer
gate outputs (low-order moments / a density / an order parameter) instead of
assuming a scalar-offset collapse. In-repo this is C8
(`MissingLemma_MiddleDecorrelationHyp`) + C3 (`MissingLemma_SumConstraintCountHyp`);
the literature's Live-Literal Lemma (Nag 2026, exponent 3 -> 3.5) is the
specific named obstruction. Concrete candidate: a density-evolution-style
residualization with a moment hierarchy of order growing in the depth d.

Honest limit: this RELOCATES the difficulty rather than dissolving it. The
top gate is a high-degree function (sign) of the middle distribution, so
closing C5 needs moment order ~n — which is why the counting stage dies
downstream. The parallel reframes "restriction doesn't collapse" into "the top
gate is high-degree over the middle distribution." A real re-framing and a
named candidate object, NOT a proof; it does not obviously jump the frontier.

Cost if wrong: loops spent on a reframing that re-hits the degree wall.
Undoable: yes (record-only, no kernel claim).
Reversed by: producing such a distributional estimator at sub-exponential
runtime (a genuine breakthrough), or a proof no bounded-order object exists.

## Sources

- [Pedagogical RG: mean-field fails at critical point (arXiv:1402.6837)](https://arxiv.org/html/1402.6837v1)
- [Lentmaier et al., Iterative Decoding Threshold Analysis for LDPC Convolutional Codes (2010)](https://www.vodafone-chair.org/pbls/legacy-m-lentmaier/Iterative_Decoding_Threshold_Analysis_for_LDPC_Convolutional_Codes.pdf)
- [Multigrid tutorial part two (UCSB)](https://sites.cs.ucsb.edu/~gilbert/cs219/cs219Spr2018/Slides/cs219-12-mgtut_part2.pdf)
- [Talagrand and the Rigorous Theory of Mean Field Spin Glasses (arXiv:2602.12595)](https://arxiv.org/html/2602.12595v1)
- [Tao, Higher Order Fourier Analysis](https://terrytao.wordpress.com/wp-content/uploads/2011/03/higher-book.pdf)
- [Lasserre hierarchy for polynomial optimization (overview)](https://www.emergentmind.com/topics/lasserre-hierarchy-for-polynomial-optimization)
- Tether figures: docs/FIGURES_TEXT.md (Fig 12 :5,:94,:117; Fig 9 :21-22,:54-55; Fig 6 :23,:27; Fig 8 :53; Fig 13 :115)
