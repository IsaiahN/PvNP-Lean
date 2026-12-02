# Web filters — deployment set (curation pass 3, 2 Dec 2026)

From the 123 typed satellites (`web_satellites.json`, pass 2 / run 258): every **PROVEN**
(`conditional: false`) entry whose quantitative form is expressible as a checkable filter on
the toy's objects — the bit-strings of {0,1}^n, the DNF terms, the cube covers, the A-sets,
the ν* values. Machine-readable twin: `web_filters_deploy.json`.

Context stamps used: runs 251–258 (corral-and-triangulate; "each theorem's constraint compiles
to a Lean-checkable type or invariant"), run 264 (the region-width calibration — note: the
calibration numbers 0.670 / 0.572 / 0.118–0.190 are **run 264's**, not runs 251–258's as the
task framing suggested; cited honestly from `region_width_n12.json`),
`trackinv_body_draft.md` (the C1–C3 preservation body). **`song_statement.md` does not exist**
in the repository; nothing was assumed from it. No other file modified.

## 1. Tier counts

| tier | meaning | count |
|---|---|---:|
| 1 | directly evaluable on the toy's data | **10** |
| 2 | needs a translation step (each translation a HYPOTHESIS until checked on the n<14 ground) | **12** |
| 3 | structural / contextual / conditional — never deployable pins | **101** |

101 = 74 proven-but-not-object-checkable + all **27 conditional** (never counted as pins).
Per category (t1/t2/t3): class-membership 0/0/37 · duality 3/3/11 · volume 4/2/5 ·
invariants 3/3/13 · circuit 0/1/11 · inapprox 0/1/9 · entropy 0/2/12 · coding 0/0/3.

The structure is stark: **every tier-1 filter is this program's own kernel-certified or
LP-campaign receipt** (pass 2's finding confirmed at deployment time — the toy's own proofs
are the only proven constraints literally about the toy's objects). All 37 class-membership
satellites are tier-3: class facts constrain the web's vocabulary, not its bit-strings.

## 2. The top-5 deployable filters (highest pin-per-cost)

| # | id | satellite | toy-form predicate | evaluated at | excludes |
|---|---|---|---|---|---|
| 1 | F-T1-02 | `inv-014` load-bound mass | every length-10 term carries load ≤ 2 of the 25 scaled weight ⇒ 12 × 2 = 24 < 25 ⇒ no 12-term DNF is correct on A12w | 51-point weighted set A12w (18 weighted ON + 33 OFF), n=12-window, ν* = 12.5 regime | any ≤12-term DNF claim in the fractional regime; general form: t < ⌈W / max_load⌉ rejected by arithmetic alone |
| 2 | F-T1-03/04 | `du-012` + `du-013` | dual weights w with every admissible cube w(Q) ≤ 1 and Σw ≥ s+1; value-class regime: integral s ≤ 11, fractional s ≥ 12 (ν* = 12.5 pinned at s=12) | any rung s; certified at the n=10 window (s=1..13) and deployed as C3 at n=12 (s=9..25) | candidates whose lower-certificate falls off the track, or whose value-class contradicts the rung's regime — this **is** C3, now typed by the theorem and made regime-aware |
| 3 | F-T1-05 | `inv-012` packing α | α(co-coverability hypergraph of the candidate's ON set) ≥ s+1 | any (n, s); exact at toy sizes, conservative greedy at the 20k-mutant scale | degenerate ON-clusters; upgrades C4 from "size ≥ observed core" to the invariant's literal form |
| 4 | F-T1-01 | `inv-013` canonical antichecker | ∀k, every 1-term DNF pattern of length k+4 errs on one of the 3 canonical points | all k (Lean receipt, case analysis, no enumeration) | any 1-term shape claimed correct on the canonical triple; the seed type for multi-term generalizations |
| 5 | F-T1-06/07/08 | `vo-006`, `vo-007`, `vo-008` | minDNF(SAT₇)=3, minDNF(SAT₈)=6, minDNF(SAT₁₀)=13 — both sides | n = 7, 8, 10 (O(2ⁿ·s) checks) | any min-DNF claim off the certified ladder; the anchors any minDNF(n) law must pass through |

Remaining tier-1: F-T1-09 (`vo-009`, no-free-lunch counting — a floor, low pin, O(1)) and
F-T1-10 (`du-014`, the weak-duality sandwich — the self-test that catches solver errors, and
the enabling lemma for #2). Tier-2 leaders awaiting their n<14 check: `ci-002` (depth-2/parity
⇒ exponential DNF for parity-type patterns), `vo-001` (DNF-volume counting), `inv-010/011`
(per-family anticorrelation and constructive-certificate prediction), `du-002` (the web's OWN
antichecker constructions must be non-uniform — a live constraint on us, not on candidates).

## 3. Deployment plan and projected region-width

**The binding-constraint fact that organizes everything** (from `region_width_n12.json`):
at the interior rungs (s=10..24) width ≈ pass_C3 — **C3 is the binding constraint at 14 of
17 rungs**; at the boundary rungs (s=9, 25) C2 binds (the ON/OFF split-ranges). So the
tier-1 set attacks exactly the binding constraint in the interior, and **no satellite can
tighten the boundary** (gap G6).

- **Wave 1 (zero cost, already certified):** compile F-T1-01, F-T1-06/07/08 as Lean types on
  the generator's output — run 251's "the generator's output is typed by the theorem-web."
  No width change expected at n=12 (the mutation class never emits these shapes); the value
  is the far-tier typing.
- **Wave 2 (cheap scans):** re-run the region-width calibration at n=12 with C3 typed by
  F-T1-03, C4 upgraded to the α-form (F-T1-05), plus the load-arithmetic check (F-T1-02) and
  the duality self-test (F-T1-10).
- **Wave 3 (regime upgrade):** C3's two-value check {s+1, s+0.5} → the regime-aware window
  (F-T1-04). The two loosest interior rungs (s=12: 0.630, s=24: 0.620) are both
  fractional/transition — exactly this filter's target.
- **Wave 4:** tier-2 filters deploy only after their check_step passes on the n<14 ground.

**Projected improvement (ESTIMATE — no region-width number here is a measurement):**
interior rungs 0.62–0.755 → **0.45–0.60**; boundary rungs 0.354/0.364 → only **0.25–0.32**
(C2-capped); **mean 0.670 → ~0.52 ± 0.06** (15–22% reduction); visible-conditioned
0.572 → **~0.41 ± 0.06** (~28%). Basis: interior width is C3-bound; if the wave-2/3 forms cut
interior C3 slack toward the C2-style ~0.50 and tighten C4 from ~0.86 to ~0.75, the composed
interior width falls by roughly a third.

**The honest ceiling:** the invisible-swap floor — mean **0.226** (range 0.19–0.27) of mutants
are zero-weight ON→ON swaps no object-level constraint sees (the calibration's own
decomposition). The projected 0.52 sits ~0.29 above that floor; closing below ~0.30 requires
the dual-object constraint (gap G1), which **no satellite provides**. The visible-boundary
sharpness (0.12–0.19) everywhere is the stretch target, not the projection. Verification:
re-run the calibration with the compiled filters; the n<14 held ground is the acceptance test.

## 4. Gap list — the web's development roadmap (no satellite covers these)

- **G1 — the invisible-swap killer.** The ~23% structural floor needs a weight-carrying dual
  object (run 257 TQ-2's candidate: A as a minimal-weight hard distribution, not a point-set).
  Missing theorem: a lower bound on the number of DISTINCT (s+1)-separated certificate sets,
  or a non-degeneracy theorem for the ν*-optimal set.
- **G2 — the exact-ν* upper certificate.** C3 checks only the lower side. Missing: an
  integrality/structure theorem for the toy's cover LP — precisely `trackinv_body_draft.md`'s
  block B1 (the strong-duality direction, the largest Lean block; no literature satellite
  supplies it).
- **G3 — an explicit finite-n cover/counting lower bound.** Volume's counting bounds are
  circuit-side and non-explicit; vo-005 stops at n=4. Missing: the Lupanov-selection-style
  argument named in run 269 (the Mathlib-import motivation) — the bridge from (8,6),(10,13)
  to a formula at general n.
- **G4 — per-family ordering dynamics.** The depth-wrapping law (run 254: wrapper-depth
  ~ (n−10)/2, deepest-first) has NO constraining theorem; run 256's finding (iii) stands.
- **G5 — the island characterization.** The recurring fractional stalls (+0.5, then +0.333 —
  runs 261, 264–265) have no predictive law; du-013 records one transition, states none.
  Missing: a degeneracy-rank theorem for the packing polytope — absent from all 8 categories.
- **G6 — a split-range satellite.** The boundary rungs are C2-bound; nothing in the 123
  pins the admissible ON:OFF ratio of a certificate set.
- **G7 — coding-shaped cover constraints.** The toy's OFF-separation is distance-like, but the
  coding category (3 satellites, thinnest) offers no quantitative rate/distance bound. Missing:
  the sphere-covering volume bound the record already names as the wanted satellite.
- **G8 — explicit hard-function witnesses at toy scale.** The only explicit exact entries in
  the whole web are the program's own receipts (pass 2's finding); ci-004's 4n is vacuous at
  toy n.

## 5. Honesty ledger

- Only `conditional: false` entries count as deployable pins: the 22 tier-1/tier-2 filters are
  all unconditional; all 27 conditional satellites sit in tier 3, none counted.
- du-001 (Lipton-Young) is flagged conditional=false but its own note says the set existence
  is conditional on hardness at size s — tiered tier-3 (also superseded at toy scale by
  F-T1-01/05/08).
- All 10 tier-1 predicates are either the satellites' literal forms on the toy's objects (8
  receipts) or machinery/floor (du-014, vo-009). F-T1-02's generalization beyond A12w and
  F-T1-04/05's cross-window laws are flagged HYPOTHESIS pending the n<14 sweep.
- Every tier-2 toy-form is a HYPOTHESIS with a named check_step; no tier-2 filter deploys on
  its translation alone.
- All projections are estimates from the calibration's binding-constraint structure; the
  re-run of `region_width_n12` with the compiled filters is the falsifier.
- No P vs NP claim. Circle unchanged.
