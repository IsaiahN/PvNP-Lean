# B1 — THE UNIT-EXTENSION LEMMA: the paper-form (run 329)
## the first block of the general case: the one-step statement's mass half

**Provenance:** the body draft's C3 (`trackinv_body_draft.md`), the du-012 weak-duality
satellite, the Song's S2. **This file is the paper gate; the Lean block follows it.**
**No P vs NP claim.**

---

## 1. THE STATEMENT (the one-step mass half, precisely)

**Setting (the toy's cover system, as formalized in `Statement.lean`):** the point
set {0,1}^n; the labeled certificate A_s (ON/OFF); the admissible cubes = the
subcubes avoiding every OFF point; the packing LP's dual = a weight-assignment w on
the ON points with **every admissible cube carrying w-sum ≤ 1** (feasibility) and
total mass Σw = ν*(A_s) (the dual value).

**B1's claim (the integral case, the common rung):**
> Given a dual solution w for A_s with Σw ≥ s+1, and a point p that is
> OFF-separated from every point of A_s and whose label is ON, the re-solved dual
> for A_s ∪ {p} achieves **≥ s+2**.

I.e. **ν*(A_s ∪ {p}) ≥ ν*(A_s) + 1** — the packing gains a full unit per
separated addition. This is C3's integral case; B2 handles the fractional case
(the stall).

## 2. THE PROOF ROUTE (three obligations) — CORRECTED BY THE PRE-TEST (run 332)

**The pre-test's catch (the empirical cycle, complete):** the NAIVE extension
(w frozen, p added at weight 1) is **FALSIFIED** — 0/65 feasible on the record's
actual rule-selections (the merge cubes of p with the support are admissible,
so the frozen-weight combo violates feasibility everywhere). The correct
mechanism is the body draft's own word: **RE-SOLVING** — the claim is about the
extended system's optimum, not the frozen extension.

**The re-solve form's empirical support (the v2 pre-test, the nu* census):**
- every integral→integral step: **Δν* = +1.00 exactly** (25+ instances,
  n=12 s=13..25 and n=14's clean runs — zero violations);
- every fractional step: Δ = +0.5, **repaired** (+1.5/+1.0 next) — the
  pair-net +1/rung average, B2's exact territory;
- **no delta ever ≤ 0** — the packing never shrinks.

- **(O1) the feasibility side (the corrected form):** B1 must CONSTRUCT the
  extended dual by ADJUSTMENT — the weights re-solved on the extended system —
  or prove the bound directly from the LP structure: the separation condition
  buys the re-weighting room. The naive-addition construction is off the table.
- **(O2) the mass side:** unchanged (arithmetic).
- **(O3)** unchanged (the ≥ form needs no integrality).

## 3. THE PROOF ROUTE'S CORE MOVE (LP duality)

ν* is the DUAL value of the packing LP; the claim ν*(A_s ∪ {p}) ≥ ν*(A_s) + 1 is
the **weak-duality direction on the extended system**: an exhibited feasible dual
of mass s+2 certifies the extended optimum ≥ s+2. The new work versus du-012:
du-012 exhibits the dual for ONE rung's shape; B1 must exhibit the ADJUSTMENT
RULE (w → w') for the general one-step, with O1's feasibility proven
structurally. **The strong-duality direction (ν* ≤ the primal optimum's matching
side) is NOT needed for B1** — the ≥ claim needs only the exhibited extended
dual. That halves B1's work versus the body draft's original estimate.

## 4. THE FALSIFIER (pre-registered)

A counterexample: A_s with a feasible w of mass s+1, a point p OFF-separated and
ON, such that **no** feasible dual on A_s ∪ {p} reaches s+2. The falsifier hunt:
the Monte-Carlo mutant machinery already computes the dual feasibility exactly
(the minimal-combos check) — the same check on the mutant web tests B1's claim
at the toy's rungs BEFORE the Lean block (the empirical pre-test, the same
discipline as the width law's predictions).

## 5. THE LEAN-BLOCK PLAN

- **File:** `Block1.lean`, imports `Statement` (banked); the light build.
- **The target:** `theorem unit_extension (w : the dual form) (hp : separated p A)
  ... : dualMass (extend w p 1) ≥ s + 2` — shaped on the banked
  offSeparated/sep_extend scaffolding.
- **The sub-lemmas:** O1's cube-separation property (the real content), O2
  (arithmetic), the extend-construction's well-formedness.
- **Est.: 2–3 sessions** (halved from the body draft's 3–5: the strong-duality
  half is not needed for the ≥ claim).

*Circle unchanged. No P vs NP claim.*
