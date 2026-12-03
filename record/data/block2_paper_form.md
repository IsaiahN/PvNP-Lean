# B2 — THE ISLAND-CONDITION LEMMA: the paper-form (run 355)
## the stall's characterization — the hard half of the body

**Provenance:** the body draft's C3-fractional case; the run-332 pre-test (the
fractional failures = the zone; the pair-census: +0.5 repaired by +1.5/+1.0,
no delta ever ≤ 0); the dual-diff census's F3 (the stall's mechanism: the
half-entries + the unit-demotions — run 341); B1b's banked arithmetic
(adjustDelta/adjustOne/adjust_mass). **No P vs NP claim.**

---

## 1. THE CLAIM

> The unit-extension (B1's +1) FAILS exactly at the characterized
> constraint-hit condition; when it fails, the failure is QUANTIZED (the
> +1/2 stall) and REPAIRED on the next rung (+1/2 + +3/2 = the +1/rung
> average preserved).

The biconditional's two halves:
- **(the soundness half)** at the stall-rungs, the characterized condition HOLDS
  (the failure is explained — no unexplained stalls);
- **(the completeness half)** outside the condition, the unit-extension
  SUCCEEDS (the integral rungs' Δ = +1.00 exactly — 0 misses in the census).

## 2. THE CHARACTERIZED CONDITION (the stall-condition's predicate)

From the dual-diff census's F3 (the fractional mechanism: points enter at
half-weight while the colliding units demote to halves), the stall's
condition on the collision structure:

**stallCond(A_s, p):** the entering point p's collision set — the support
points q whose admissible cubes contain both p and q — contains a
DEGENERATE cluster: a set of support points whose weights CANNOT be
demoted/promoted to absorb p's unit without violating the cube-cap on some
admissible cube. Formally (the B0/B1b vocabulary): there is NO choice of
demote/promote classes (satisfying the disjointness + the monotonicity)
whose adjusted dual makes every p-covering admissible cube carry load ≤
cap − 1 while the mass nets +1.

**The quantization's source:** the collision-cluster's packing-degeneracy
rank forces the half-weights — the run-264 candidate (the lag's denominator
tracks the degeneracy rank; the dyadic sub-case = the rank-2 zone) — the
census's F3 shows exactly the half-demotion mechanism at n=14's s=13→14.

## 3. THE DATA SIDE (banked — the condition's empirical anchors)

- The run-332 pre-test: the fractional steps' failures (0-feasible at the
  naive form) = the zone; the integral steps' +1.00 (0 misses);
- The pair-census: +0.5 repaired by +1.5/+1.0 — the staggered-pair
  structure (S2c) — the repair is the DEMOTION'S RELEASE: the next rung's
  point enters where the demoted units' slack has opened;
- The lag-spectrum: the halves (n=12's island, n=14's first zone), the
  thirds (n=14's second bite), the quarters (n=14's dual weights) — the
  degeneracy-rank ladder (the run-264 candidate, now with the mechanism's
  F3 form).

## 4. THE PROOF OBLIGATIONS (the two halves' Lean shapes)

- **(the soundness half)** `stall_failure_explained`: at a fractional rung
  (the measured ν* = s + 1/2), the stall-condition HOLDS — the proof: the
  fractional ν* ⟹ the dual's structure ⟹ the collision-cluster's
  degeneracy (the LP-duality argument — the fractional optimum's
  complementary-slackness structure is the mechanism);
- **(the completeness half)** `no_stall_outside`: outside the condition,
  the adjustment rule (B1b's constructive form) SUCCEEDS with the full
  unit — the proof: the exchange-set's existence (O1′, the
  counting-selection target) at the non-degenerate collision structure.

## 5. THE FALSIFIER (pre-registered)

- A fractional rung OUTSIDE the characterized condition (an unexplained
  stall) — the soundness half falsified;
- An integral rung INSIDE the condition (a missed stall) — the completeness
  half falsified;
- A lag with a GROWING denominator (the run-316 P-2's falsifier, the track
  law's standing test at n=16).

## 6. THE LEAN ROUTE

Block2: the stallCond predicate (the collision-cluster degeneracy, on the
B0/B1b structures) + the two halves. The soundness half needs the
LP-duality's complementary-slackness structure formalized (the new
formalization — the body's deepest block); the completeness half rides
O1′. Est.: 3–5 sessions (the deepest block in the body).

*Circle unchanged. No P vs NP claim.*
