# What the depth-stratum findings mean

Framework-free statement of what the depth-2 -> depth-3 work actually establishes, as
mathematics. No Tether/WATSON terminology. No P vs NP claim. Records-only; the Lean
receipts are in `lean/`; the raw loops are in `papers/loop_settlement_dial_5*.md`.

## Scope and evidence stamps

Every claim below carries its scope and evidence grade:

| Claim | Stamp |
|---|---|
| No poly-range state works (13 candidates) | **scoped negative**, tested candidate families only (not a universal impossibility proof) |
| Exponential-range argument (`2^{Theta(n)}`) | **state-based recursions only** (does not bound non-state algorithms) |
| Read-layer exchangeability explains the failure | **structural lens, not proven exhaustive** of all possible depth-3 algorithms |
| `T => depth-3 CAPP` | **claimed reduction, one-way, not kernel-proven** (`CAPP => T` not claimed) |
| "Ground-certified" / exact measurements | **Python exact computation**, not a Lean kernel proof |
| Non-natural pool contains only proof methods | **known objects only** (does not exclude a future non-natural state) |
| GCT border-multiplicity gap (`n=3,4` only; none at `n>=5`) | **scoped, small-n** (not a general-n theorem) |
| Agreement across ~60 loops | **mostly one evidence pool** (shared Python machinery; `dial_59` vs `dial_60` is independent) |
| `T` must be non-natural | **claimed, needs re-derivation** (natural-proofs constrains lower-bound proofs; the Williams/algorithmic method already evades it, so requiring the algorithm component itself to be non-natural may conflate algorithm and proof) |

## The setup

A depth-d threshold circuit is a stack of layers, each layer a threshold gate reading the
previous layer. The question is whether its acceptance probability `P[output = 1]` can be
computed in sub-exponential time (CAPP).

The natural approach is a **layer-count recursion** (density evolution): track the
distribution of the **count** of 1s at each layer, assuming each layer's output vector is
**exchangeable** -- uniform over all vectors with the same count -- and push it through one
threshold layer at a time.

## The core statement

> **The depth-2/depth-3 boundary is the exchangeability of the layer you read.**

- **Depth 2:** the recursion reads the **raw input**, which is i.i.d. and therefore
  exchangeable. The count distribution determines everything. The recursion is **exact**
  (this is what the depth-2 formalization, the "mint", certifies).
- **Depth 3:** the recursion must read the **hidden layer**, whose outputs are a
  deterministic function of the shared input and therefore **correlated**. The count no
  longer determines the joint law. The recursion is **inexact**.

So depth 2 works and depth 3 fails for one and the same reason: whether the read layer is
exchangeable. The decisive quantity is the read layer's **exchangeability defect** (how far
its law is from uniform-over-count-classes), not the depth per se.

## Quantitative findings (exact, measured at n = 8..16 by brute force)

- The recursion is **exact at depth 2** and **inexact at depth 3**; the failure is at the
  **second hidden layer**.
- The exact sufficient state is the **joint distribution of the read layer**, of **range
  `2^{Theta(n)}`** -- exponential. (It is compact to *write down* in `O(n log n)` bits, but a
  recursion must carry a *distribution over the range*, which is exponential.)
- **No poly-size state in the tested candidate families works** for the general
  (asymmetric-wiring) circuit: 13 candidate states tested by exact computation, all leave a
  positive residual (floor `~1e-2`).
- **Known non-natural candidates add nothing:** a PRF-derived state behaves like a random
  hash; a "learned" state likewise; an advice/lookup state gives residual zero *trivially for
  any state* (it is just the ground conditional, law of total probability) -- a falsifier, not
  a recursion.
- The **only** poly-size exact state is when the read map is **count-measurable** (depends
  only on the count): there the recursion is exact with an `n+1`-size state, for every value
  of the exchangeability defect.

## What this means

1. **It localizes a known barrier precisely.** The field has known since roughly 2014-2016
   that depth-3 `TC0` CAPP is stuck at the "middle-layer decorrelation" step. This work
   reproduces that barrier from the density-evolution angle and pins it down: the failure is
   at the **second hidden layer**; the criterion is the **read layer's exchangeability
   defect**; the cost of the exact state is `2^{Theta(n)}`.

2. **It is a scoped negative, not a lower bound.** It rules out a *class* of approaches --
   layer-count recursions, moment/cumulant methods, restriction methods, symmetrization, and
   non-natural states -- for the general circuit. It does **not** prove depth-3 CAPP is
   impossible, and it proves **no** circuit lower bound.

3. **It explains depth 2 and depth 3 as one phenomenon** (read-layer exchangeability) rather
   than two unrelated facts.

## What it does not mean

- **Not** a proof that depth-3 `TC0` CAPP is impossible (that would be a major lower bound; we
  have a *barrier for methods*, not a lower bound).
- **Not** a P vs NP or `P/poly` result. Nothing here touches those.
- **Not** a new general algorithm. The restricted case (count-measurable read maps) gives a
  cheap exact algorithm, but the general circuit is outside it.

## New vs. known

- **New:** the **order parameter** (the read-layer exchangeability defect) as the exact
  criterion; the **poly-description vs exponential-range** distinction (the obstruction is
  the *range*, not the description length); and **exact measurements** (defect `~0.44` at
  layer 1; residual floor `~1e-2`; exact-state range `2^{Theta(n)}`).
- **Known:** the underlying barrier (middle-layer decorrelation). The literature already
  states that depth-3 `TC0` CAPP is open. This confirms it; it does not discover it.

## Bottom line

**A precise, measured characterization of the depth-2 -> depth-3 barrier in threshold-circuit
CAPP, from the "can a layer-count recursion do it?" angle.** The boundary is the read layer's
exchangeability; the exact state for state-based recursions is exponential; no poly-size state
in the tested candidate families -- natural or non-natural -- works for the general circuit;
the only escape in this class is a restricted stratum. A sharp scoped negative with a new order
parameter, confirming rather than overturning what the field believes -- making the wall
concrete, local, and measurable instead of folklore.

It does **not** move P vs NP, and it does **not** produce the depth-3 algorithm. It tells you
**exactly why the obvious way to build one fails, and exactly where.**

## Pointers

- Loops: `papers/loop_settlement_dial_59.md` (recursion), `..._dial_60.md` (order parameter),
  `..._dial_61.md` (cover / read-map symmetry), `..._dial_62.md` (ground certification).
- Synthesis records: `papers/tier3_loop_cycle14.md` .. `cycle19.md`.
- The conditional Lean skeleton for the recursion lives in `lean/FrontierTC0Shadow.lean`
  (`C2 MidWireRestrictionHyp`, `C8 MiddleDecorrelationHyp`).
