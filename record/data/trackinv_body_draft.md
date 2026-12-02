# THE TRACK INVARIANT'S PRESERVATION BODY — the paper-proof sketch (run 262, draft 1)

## The one-step statement (the loop-body's target)

**The induction's step case:** given a certificate-set A_s at rung s with
- (P1) every point OFF-separated from every other distinct point,
- (P2) every point's toy-label ON,
- (P3) ν\*(A_s) ≥ s+1 (the track law's value at s),

the rule's extension to rung s+1 produces A_{s+1} = A_s ∪ {p} (p the rule's selected
new point) such that:
- (C1) A_{s+1} remains mutually OFF-separated,
- (C2) p's label is ON,
- (C3) ν\*(A_{s+1}) ≥ s+2, i.e. the track law's value at s+1.

Then the loop closes: TrackInv(s) holds for all s by induction, base case certified
(the s=1 receipts).

## The one-step argument, part by part

### C1 (separation preservation) — mechanical, the atom exists

sep_extend (kernel-checked, Statement.lean) reduces C1 to: **p is OFF-separated from
every point of A_s.** The rule's obligation is therefore the one-step check: the rule
must SELECT p such that p differs from every existing point on some position. This is
the rule-specific half. Two observations make it tractable:

1. The A-sets' points are sparse in the {0,1}^n cube (|A_s| ≪ 2^n: at n=12, ~166
   points of 4096 at s=21). A randomly drawn ON-point is separated from all of A_s
   with high probability — the rule's selection can be guided by the separation test
   itself, which is linear-time per candidate.
2. The empirical record shows this never failed across 45+ rungs: the selection is
   not fighting the constraint, it is surfing the cube's sparsity.

**Sketch verdict: C1 is the easy half — the rule's separation check is polynomial per
candidate and the sparsity argument covers the existence side. The Lean block is a
sep_extend application plus the rule's selection-correctness lemma.**

### C2 (label preservation) — trivial given the rule's domain

The rule selects from the ON-point set of SAT_n (the satisfiable encodings), so p's
label is ON by construction. The Lean block is the selection's domain-membership
lemma. **Sketch verdict: mechanical.**

### C3 (the track law's step) — the real content, and the two-case structure

The step's claim: ν\*(A_s ∪ {p}) ≥ s+2 given ν\*(A_s) ≥ s+1. The mechanism (from the
data's structure):

- **The integral rungs (the common case):** the added point p extends the fractional
  packing by a full unit — the dual weights' adjustment: the new point's dual weight
  enters at 1, the existing weights carry over. Formally: the packing LP's optimum
  gains ≥ 1 when a feasible dual-feasible point joins with unit weight. The key
  lemma-candidate: **the unit-extension lemma** — if the dual solution for A_s assigns
  total mass s+1 and p is OFF-separated from all A_s points, then re-solving with p
  added yields ≥ s+1 + 1 − ε, and integrality at the measured rungs gives exactly
  s+2 on the track.
- **The fractional rungs (the island):** the rung where the mass cannot reach s+2 —
  the +0.5 stall — is where p's addition does NOT extend the packing cleanly: the
  island's shape-clusters (the w-vectors' evidence) force the half-weights. The
  step-case splits into two sub-cases by the rung's kind, and the track law's pair-
  structure (fractional +0.5, next integral +1.5) is the formal expression of the
  two sub-cases alternating.

**Sketch verdict: C3's integral case is the clean half (the unit-extension lemma —
provable by LP-duality structure, the established toolkit). C3's fractional case is
the harder half: it requires characterizing WHEN the unit-extension fails — the
constraint-hit condition. That characterization is the transition-lemma's content
(the checklist's next item).**

### C3's honest dependency note

The unit-extension lemma's proof needs the LP-duality structure formalized on the
toy's cover system — the weak-duality direction is already in the record (the rung
certificates, du-012 in the satellite library); the strong-duality direction is the
new formalization work. This is the largest single Lean block in the body's forecast.

## The body's block-forecast (revised with this draft)

| Block | Content | Est. |
|---|---|---|
| B1 | the unit-extension lemma (the LP-duality structure) | 3–5 sessions |
| B2 | the island-condition lemma (the stall's characterization) | 2–4 sessions |
| B3 | the rule's selection-correctness (the separation + the domain) | 2–3 sessions |
| B4 | the step-case assembly (C1∧C2∧C3 from B1–B3) | 1–2 sessions |
| B5 | the loop-closure + the base-case wiring | 1 session |
| **total** | **the body** | **~9–15 sessions** |

The 15–25 block-count's refinement: this draft's forecast is 9–15 SESSIONS (the
sessions ≈ 1–2 blocks each with the farm's parallel leaves). The roadmap's Phase-I
estimate holds or tightens.

## What falsifies this draft

- A rule-selected point that fails separation at some reachable rung (C1's
  counterexample) — hunted by the falsifier scripts.
- A track-law violation: any rung where ν\* < s+0.5 or > s+1 (none in 45+).
- A unit-extension failure OUTSIDE the characterized stall-condition (the island's
  boundary moving unpredictably — watched at n=14's extension and n=16).

No P vs NP claim. The draft is the paper gate; Lean follows it.
