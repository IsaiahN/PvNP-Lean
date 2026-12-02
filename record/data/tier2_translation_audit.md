# THE TIER-2 TRANSLATION AUDIT (run 318)
## the web's 12 translation-needed filters: testability at the n≤14 toy ground

**Frame provenance:** `web_filters_deploy.json` pass-3 (the tier-2 list),
`web_satellites.json` (the 123), the survey's discipline. **Every translation is a
HYPOTHESIS until checked against the n<14 ground** — this audit classifies each by
its check-form and names the check. **No P vs NP claim.**

---

## GROUP A — data-checkable on the persisted toy ground (the next light items)

### F-T2-09 · the measure chain (s ≤ bs ≤ deg ≤ D ≤ C)
- **The check:** compute the five measures of the toy's ON-set indicator at
  (n, rung) — sensitivity, block sensitivity, degree (the Fourier degree over GF(2)),
  deterministic DT depth, certificate complexity — and verify the chain per point
  set. The chain is PROVEN in the literature; the filter is a CONSISTENCY check on
  any candidate's claimed measure values (a self-test class like the Yao sandwich).
- **Cost:** feasible at n ≤ 14 (16K inputs; bs is the expensive one — bounded search).
- **Verdict: READY — the harness is the next light build.**

### F-T2-07 · the Tseitin anti-correlation — DOWNGRADED TO GROUP D (run 319)
- **The honest outcome of the proxy design:** the anti-correlation
  (proof-hard ⟺ circuit-easy) needs family-DIVERSE data — families where the two
  sides diverge. The toy's families are all SAT_n-encodings, and the run-241
  lockstep observation shows the toy's two sides DID NOT diverge at n=12 — the toy
  can verify the COUPLING (the lockstep), not the anti-correlation. The check
  needs a family-diverse generator (Tseitin-style toy families) — a named build.
- **Verdict: GROUP D — the family-diverse generator is the named instrument.**

### F-T2-08 · the BSW one-directional predictor — consistent, no discriminating instance
- **The honest outcome:** the toy's certificates ARE constructive (the A-sets are
  explicit, the selection is poly-time per candidate) and the DNF-side tracks
  (the ν* record) — the implication's toy-side is satisfied structurally. The
  FALSIFIER (a DNF-hard family with only constructive certificates) has no toy
  instance yet; it fires only on the family-diverse ground (F-T2-07's instrument).
- **Verdict: CONSISTENT — the discriminating instance awaits the generator.**

## GROUP B — standing strategy/scope constraints (deployed as discipline, not data)

- **F-T2-04 (the non-uniform antichecker constraint):** the program's own
  constructions must be non-uniform/per-n or accept the average-case form.
  **Verdict: COMPLIANT by construction** — the receipts are per-window, no uniform
  family is claimed; the constraint stays standing on every future construction.
- **F-T2-05 (Cook–Reckhow ceiling) / F-T2-06 (the Czerner asymmetry):** the ceilings
  on what a cheap NO-certificate can deliver — the program's HARD RULE (no P vs NP
  claim without a ground-certified receipt) already instantiates them.
  **Verdict: STANDING — restated as the receipts' discipline, no new work.**
- **F-T2-10 (the ℓ0 hardness scope):** min-DNF is an ℓ0-type problem — no poly-time
  optimality witness claims at scale. **Verdict: STANDING scope pin.**
- **F-T2-03 (the exact-catalog scope):** claim-scope pinning at n ≤ 4.
  **Verdict: STANDING scope pin.**

## GROUP C — scope-deployable, no current instance

- **F-T2-01 (the AC0/parity toy filter):** pins PARITY claims (no s < 2^(n-1)-term
  DNF computes parity) — the toy's function is SAT_n, so the filter binds any future
  parity-side translation of the ladder, not the current objects.
  **Verdict: SCOPE-DEPLOYABLE — fires on the first parity-side claim.**
- **F-T2-11 (Goldreich–Levin):** the lower filter (recovery claims from agreement
  < 1/2 are excluded) — fires on predictor claims; none exist on the record yet.
  **Verdict: SCOPE-DEPLOYABLE.**

## GROUP D — needs an instrument before it can be checked

- **F-T2-02 (the Shannon–Lupanov DNF-volume form):** the distinct-function count of
  s-term DNFs at n=8 is combinatorially explosive by naive enumeration — needs a
  counting instrument (Burnout-type or DP-over-patterns) before the
  "some function needs > s terms" form is evaluable.
  **Verdict: DEFERRED — the counting instrument is a named future build.**
- **F-T2-12 (the DP threshold gaps):** the sample-complexity separation on the toy's
  A-sets needs its own mini-instrument (the ON-vs-OFF sample asymmetry).
  **Verdict: DEFERRED — the least toy-shaped of the twelve.**

---

## THE AUDIT'S BOTTOM LINE

**1 filter is data-checkable NOW** (F-T2-09's harness) — the next light
item; F-T2-07/08 moved to Group D on the proxy-design honesty (run 319). **4 are standing discipline** (already instantiated
in the program's rules). **2 are scope-deployable** (no instances yet). **2 need
instruments** (named builds, deferred). The tier-2 layer adds no new heavy work —
its checkable half rides data already persisted.

*Circle unchanged. No P vs NP claim.*
