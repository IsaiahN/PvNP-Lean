# B1b — THE SLACK GUARANTEE'S MECHANISM: the paper-form (run 341)
## the constructive adjustment rule, read from the record's dual-diff census

**Provenance:** the dual-diff census (run 340, b1b_dual_diff.py — the
consecutive w-map diffs over the whole n=12 and n=14 ladders), B1a's banked
conditional form (Block1.lean), the run-332 correction. **No P vs NP claim.**

---

## 1. WHAT THE CENSUS REVEALED (the mechanism's empirical form, three facts)

- **(F1) THE SUPPORT IS MONOTONE:** depart = 0 in all 49 observed steps. Points
  never leave the dual; the certificate only grows. (A structural invariant
  worth its own lemma — it strengthens B3: the rule never needs to drop.)
- **(F2) THE INTEGRAL MECHANISM:** enter 1–3 new points at weight 1 (often with
  0-weight placeholder entries), plus a symmetric (0↔1) exchange set among the
  persisting points, netting exactly +1.
- **(F3) THE FRACTIONAL MECHANISM (the stall's signature):** points enter at
  HALF-weight while existing units DEMOTE to halves (n=14 s=13→14: three
  half-entries + several (1→0.5) demotions); the repair step promotes them
  back (s=14→15: (0.5→1.0) promotions). The constraint-hit is the demotion.

## 2. THE CONSTRUCTIVE RULE (B1b's candidate — the paper statement)

**The adjustment rule (the re-solve's constructive form):** given the dual w on
A_s and the separated ON point p:

- **the integral form:** enter p at weight 1; for every support point q whose
  cubes collide with p (the admissible cubes containing both carry w(q) that
  would violate feasibility), demote q to 0 and compensate by promoting an
  exchange-set of 0-weight points to 1 — the promotion set chosen among the
  points whose cubes avoid the demoted q's collisions. The net: +1.
- **the fractional form (B2's bridge):** when the collision structure cannot
  absorb full units, enter at 1/2 and demote the colliding units to 1/2 —
  the stall, netting +1/2, with the promotion-repair on the next rung.

**The proof obligations this reframes:**
- **(O1')** the exchange-set's EXISTENCE: for every demoted q, a promotion set
  of 0-weight points exists that restores feasibility — the counting-selection
  argument (B3's machinery) applies to the promotion candidates.
- **(O2')** the mass arithmetic: the demotions' loss is exactly offset by the
  entries+promotions (the census's net +1 — the arithmetic identity to verify
  per step).
- **(O3')** the monotonicity (F1) as the invariant: the rule never departs —
  provable if the demotions go to 0 within the retained support (the points
  STAY in the certificate with weight 0 — matching the census's 0-weight
  placeholder entries).

## 3. THE RELATION TO B1a (the banked half)

B1a's slack condition (every non-erring p-covering cube carries load ≤ cap−wp)
is what the ADJUSTED dual satisfies: after the demotions, the colliding cubes'
loads DROP, buying exactly the slack p's unit needs. **B1a + the adjustment
rule = the unit-extension theorem** — the theorem's shape is now complete on
paper: B1a (banked, kernel-checked) consumes the adjusted dual; the adjustment
rule's feasibility is O1'–O3'.

## 4. THE FALSIFIER (pre-registered)

A step where the exchange-set does NOT exist: a demoted q whose collision
structure admits no promotion set restoring the mass — the census would show
it as a step with net < +1 at an integral rung. The record: zero such steps
(the Δ census: +1.00 at every integral step, 0 misses). The falsifier's
standing test: every new rung must continue the pattern.

## 5. THE LEAN ROUTE

Block1b: the adjustment rule's construction (the enter/demote/promote
operations as explicit list transformations on the B0 `extendW`/`loadW`
machinery) + O1'/O2'/O3'. The census's data validates the rule's every
ingredient before the Lean block. Est.: 2–3 sessions (the rule's construction
is the work; the arithmetic is mechanical).

*Circle unchanged. No P vs NP claim.*
