# Loop settlement_dial_46: pipeline assembly — MAJ reduction field + prescreen/wire/residualization kernel lemmas; restriction stage is the exact depth≥3 break (dial_48 terms); depth-2 Tier B path named

Scope: Tier C frontier link, ESTIMATOR SPRINT PRIORITY
(user direction 2026-12-23: dial_46 pipeline assembly is
sole priority after dial_44/42 receipts; GCT line closed).
FRAMING (user ruling): Tier B governs the frontier-link
done-when. Tier B object = depth-2 THR∘THR (CTW shape,
CappThrThrHyp, size n^{2.5-eps}) — ACHIEVABLE settlement
path. This loop's pipeline at depth 2 IS the Tier B
settlement critical path; every depth≥3 field below is
CARRIED-BLOCKER side-investigation, not settlement.
Parallel depth-3 track (tier3_loop_cycle01 + dial_49/50,
K-cumulant dichotomy landed 3ac55b59) is cross-referenced
only — no overlap with this file's pipeline fields.
HEAD at start: dial_44/42 joint commit `80774f63`.
No P=NP/P!=NP claim; milestone-only labels carried.

DECIDES: stage-by-stage verdicts for the cobble pipeline
(0) MAJ normalization → (1) prescreen DP → (2) wire-charged
restriction → (3) exact residualization → (4) multiscale
counting + signed rectangular multiplication →
(5) prob-rank bottom (optional) → (6) HHTT shortcut,
on death families F_repMaj^d / random-subset Maj /
F_nested / identity gates. HOURS: kernel lemmas (§54);
python exact wire/restriction terms (dial_48 prior +
this room spots). PRIOR: dial_48 (restriction-first
sweep: 0/33 core PASS, P21 prescreen∪MOMLP sole assisted
pass), dial_47 (breadth filter), litwatch_tc0_01
(CTW/Nag depth-2 restrictions), watson_tc0est_01 (C1/C4/C7/C8).

## STAGE VERDICTS (exact terms)

(0) MAJ NORMALIZATION — field named, equivalence NOT
kernel-proved. Chen–Williams CCC19 (LIPIcs.CCC.2019.19,
opened at abstract/snippet level this room: "new
simulations of THR circuits by circuits with MAJ gates";
"Similar results hold for depth-d linear threshold
circuits and depth-d MAJORITY circuits" — Dagstuhl
SEARCH-TEXT; exact overheads unfetched, PDFs blocked).
§54 `MissingLemma_MAJReductionHyp.sim`: ∃k,a≥1,
∀d C(THR), ∃C'(MAJ), sizeMAJ ≤ a·sizeTHR^k ∧
acceptProb equal. Tier B instantiation needed: d=2 only
(THR∘THR CAPP iff MAJ∘MAJ CAPP per user ruling framing
of CW19). Exact overhead theorem: NOT opened this room —
recorded as missing datum, field conditional only.

(1) PRESCREEN — kernel lemma + dial_48 P21 spec.
`prescreenDPStates_le` DISCHARGED (§54): ∏(sᵢ+1) ≤
2^{Σsᵢ}; single gate n+1 states. Dial_48 §4 sole
prescreen-assisted PASS P21 (δ=0.7, α_top=0.5 balanced,
MOMLP r(n)=max(2,round(½·n^0.3))): randSubEns0/2 both
core-pass (bias80 +0.0021/+0.0103, log2cost(80)=57.6 ≤ 58.5)
WITH prescreen credit (ident/thrshift/repMaj/dumtail/
nested/exp/shared exact by DP classes dial_13). Kernel
stage for dial_46: P21 point is the ONLY kernel-test
target (§54 fields below); dead points not resurrected.

(2) WIRE-CHARGED RESTRICTION — DIES at depth≥3 (exact).
Dial_48 §2 (exact rational counts, n=80): dense bottom
gates stay nonconstant ≥0.98 at every δ≤.9 (repMaj 1.0000
δ≤.7; randSubEns 1.0000 δ≤.7, 0.9801 δ=.9); live-wire
fraction ρ·W (full-support families at Θ(n²) live wires).
This room spots (python, n=12/100): wire-touch fractions
0.56–0.75 of total wires touching live set at δ=.5.
Nag wire-charged accounting is DEPTH-TWO only (litwatch
N2: wires n³/polylog, "charges only the bottom gates
touching a restricted set of live variables", opened
Zenodo quote; N3 tradeoff n^{7/2}/polylog L^{-c} advantage;
N4 SYM pairs n⁴/polylog sub-shape) — correction to refs-map
"depth-d extension" phrasing applied. Black-box wire
ceiling exponent 3; 3.5 needs named Live-Literal field
(census, dial_48 §2.2 — not in §54 fields; recorded missing).
Kernel: `wiresTouching_le` DISCHARGED (count bound only).

(3) EXACT RESIDUALIZATION — per-gate exactness kernel-proved,
zero-bad-columns FAILS at depth≥3 (exact term).
`residualization_exact` DISCHARGED (§54): single THR gate,
fixing inputs outside S shifts threshold by exact integer
offset sum — zero error, composes level-by-level by
equality substitution (induction recorded here; single-gate
lemma is the kernel content). BUT cobble stage-(3)
invariant "deterministic zero bad columns" requires every
bottom gate const after restriction: dial_48 §2.3 exact
term — depth-3 scalar-collapse probability ≤2.4e-06 at
n=80 (every δ; worst cell 1.05e-02 at n=30,δ=.9):
residualization form exists at depth 3 for an L2 gate iff
≤1 L1 input nonconstant, which fails w.p. ≥1−2.4e-06.
Stage (3) in cobble form DIES at depth≥3 before counting;
at depth 2 residualization is exact (per-gate lemma) and
zero-bad-columns is the desaturation question of stage (2)
(dense gates stay nonconstant ≥0.98 — no sparsity created).

(4) MULTISCALE COUNTING + SIGNED RECTANGULAR MULTIPLICATION
— downstream, never reached at depth≥3 (stage 2/3 death);
at depth 2: CTW/Nag counting machinery lives (litwatch
N1: XOR-of-two THR∘THR n^{2.5-eps} gates, slides opened,
exact exponent SEARCH-TEXT; N2-N4 wire caps above).
Kernel: `totalError_le` (triangle composition) DISCHARGED;
signed-rank inputs from dial_06 profile dichotomy
(banked: whole-block P=s+1 vs generic P=2^s).
Error allocation: with exact residualization, stage errors
are counting-only: total ≤ Σ stage errors (kernel lemma);
allocation recurrence vs o(1) is paper arithmetic in
dial_48 sweep (0/33 core; P17 best-bias runtime-dead
110.5 vs 71.1 at n=80; P21 prescreen-assisted pass §1).

(5) PROB-RANK BOTTOM — optional module, depth-2/bottom-3PTF
only. Limaye MFCS25 (watson C7 opened): ACC0∘3-PTF exact
counting O*(2^{n-n^{eps(d)}}), s≤2^{n^eps}, M≤2^{n^delta};
degree ≥4 open inside MFCS25 (Remark 2 via litwatch N8).
§54 `MissingLemma_ProbRankBottomHyp` named (bottom3-gated
accurate + rank_bound field), NOT inhabited.

(6) HHTT SHORTCUT — banked survivor (§15 dial_09):
`PrgTc0EstimatorHyp` wire-bounded class (wires ≤n^{1+δ},
δ≤200^{-d} exact constant watson C1 Thm I.1). Pipeline
branch when wires under budget; general wires
Θ(n^{c+1}) exceed it (exact failing term, dial_09/14).

## ASSEMBLED SHAPE (conditional, depth-2 Tier B instantiation)

`MissingLemma_PipelineHyp` (§54): estimate/err/runtime/
fast/accurate + additive runtime/error composition fields
(stage bound functions). `pipeline_conditional` DISCHARGED.
Tier B reading: at d=2 with MAJ normalization (stage 0
field) + P21 prescreen∪MOMLP counting (stage 4 kernel
terms §52/dial_42 + prescreen §54) + Nag/CTW wire caps
(stage 2 depth-2 forms), the pipeline is the Tier B
settlement path (CappThrThrHyp shape); at d≥3 stages
(2)(3) die by the exact terms above — carried blocker,
coordinated with tier3/dial_49-50 track (K-cumulant
dichotomy), not this file's claim.
PIVOT RULE (user-approved, recorded): if dial_46 were
clean-negative at depth 2 as well, first one time-boxed
GCT border-multiplicity room, close GCT push if trivial
finite pattern, accept restricted-class frontier as
SCOPED NEGATIVE; here dial_46 is negative only at
depth≥3 (stages 2/3), depth-2 Tier B path remains live
via CTW/Nag/P21 fields — pivot not triggered.

## DOPPLER

Cluster: pipeline stage terms. N_before 6 (stages 0-5
untested as composition); N_after 6 (stage verdicts:
0 field-named, 1 prescreen P21 spec, 2 DIES depth≥3
exact, 3 per-gate exact + zero-bad-columns dies depth≥3,
4 downstream-not-reached depth≥3 / live depth-2,
5 optional bottom-only, 6 banked branch); zoom +1
(restriction-stage level); error_named yes (collapse
≤2.4e-06 @n=80; dense nonconstant ≥0.98; wire ceiling 3
black-box). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §53+§54 combined file (see dial_45 record).
- Axioms: all `#print axioms` (incl. §54 prints:
  prescreenDPStates_single/le, wiresTouching_le,
  residualization_exact, totalError_le,
  pipeline_conditional, probRankBottom_conditional)
  subsets of trio or none; `sorryAx` none.
- SLOT OVERLAP DISCLOSURE (breach, from dial_44/42 loop):
  concurrent builds ~06:20 (direct build.lock deletion +
  relaunch while previous build running) — recorded in
  dial_44 record; clean single builds since recovery;
  no lock deletion this loop.
- Numerics: python exact wire-touch counts (this room,
  temp dial46_wires.py) + dial_48 exact rational terms
  (banked record, cited); kernel certificates decisive
  where marked DISCHARGED.
- No P=NP/P!=NP claim. Tier B = settlement (depth-2);
  depth≥3 = carried blocker (tier3/dial_49-50 track).
