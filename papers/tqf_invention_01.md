# TQF invention 01: Thresholded Quadratic Form extraction test on 100 random depth-3 TC0 circuits (n=10, m=100) — NO SURVIVOR (exact TQF representation exists for only 35/100; rank filter vacuous at n=10)

Scope: parallel invention room (python-only, no slot use, no
Lean build). No P=NP/P!=NP claim. Scripts+results in
`C:\Users\Admin\AppData\Local\Temp\opencode\tqf_invention\`
(run_tqf.py, results.json), uncommitted scratch per brief;
this record is the committed artifact (record-only commit).
Sister dial_44/42 build in flight untouched (no
SettlementDialShadow.lean edits, no build-slot launches).

DECIDES: whether random depth-3 TC0 circuits (spec shape:
100 bottom LTFs over n=10 integer weights in [-10,10],
one top THR; two threshold layers) admit exact TQF
representations `sign(x^T A x + b^T x + c)` of rank ≤15.
Ground: exact evaluation on all 2^10 inputs; LP exact
feasibility (HiGHS) for representation existence.

## RESULTS (100 circuits, seed 20261223)

- Ridge extraction (closed-form ridge alpha=1e-6, 10^4
  samples, symmetrized A): rank(A) = 10 for all 100
  (rank_avg=10.0, rank_max=10). Rank ≤15 count: 100/100 —
  VACUOUS at n=10 (10x10 matrix rank ≤10 always): the
  instructed rank filter cannot discriminate at this n.
- Ridge exact fit on all inputs: 16/100 (fit_all_avg
  0.931006, min 0.771484).
- Exact LP feasibility (exists A,b,c with
  (2f-1)(x^TAx+b^Tx+c) ≥ 1 on all 1024 inputs):
  FEASIBLE 35/100, INFEASIBLE 65/100. LP solution ranks
  ≤10 (max 10; some rank 0 = constant circuits).
- Runtime: ridge extraction avg 0.0070s/circuit;
  total incl. LP 4.54s/100.

Verdict terms: exact TQF representation FAILS to exist
for 65% of random circuits (LP infeasible — floating-point
solver verdicts on an exact rational feasibility problem;
ridge fits corroborate: only 16% exact, mean fit 0.931).
A fortiori no rank-o(n) TQF representation scheme covers
random depth-2/3 threshold circuits at m=100. The
instructed survivor criterion (≥90 rank ≤15) is met
vacuously (100/100) but is meaningless without exactness:
rank of a non-representing approximate quadratic is not
a representation. TQF PATH FAILS at the representation
step itself, before any rank or evaluation-cost question.

## LEMMA (no-survivor form, recorded)

There exist depth-2 threshold circuits on n=10 variables
with 100 bottom LTFs (integer weights in [-10,10]) admitting
NO exact TQF representation `sign(x^T A x + b^T x + c)` of
any rank (LP infeasibility certificates, 65/100 random
instances in this sample). Consequently no TQF-based
estimator covers general depth-3 TC0 at m=n^c: the
representation step already fails on random instances.
Asymptotic rank-Ω(n) lower bound for TQF representations
of threshold circuits is NOT proved here (n=10 sample;
recorded as evidence-backed conjecture only).

## DOPPLER

candidates=100, rank_avg=10.0, pass_rate: rank≤15 100/100
(vacuous), exact-representation (LP) 35/100, ridge
exact-fit 16/100; fit_avg=0.931006 (ridge, all-inputs),
time_per=0.0070s ridge (0.045s incl. LP).
N_before=100, N_after=3 (rank-vacuity term; LP-infeasibility
term 65/100; ridge-fit gap term), error_named=yes
(65 exact LP-infeasible instances; fit_all_min 0.771484),
rate=exact-representation 0.35, chirp=survivor-test
collapses from vacuous rank pass to exactness fail,
ETA=undefined, triangulation: three-way agreement
(ridge fit <1 on 84, LP infeasible on 65 ⊇ ridge-fail
set overlap consistent: LP-feasible 35 ⊇ ridge-exact 16).

## CONCLUSION

TQF path fails; pivot to GCT or accept restricted-class
frontier as scoped negative (per brief). No Lean skeleton
written (no survivor; FrontierTC0Shadow untouched).
No P=NP/P!=NP claim.

## Receipts

- Python only; no slot use, no Lean build launched.
  sklearn unavailable in env: ridge solved in closed form
  (normal equations, alpha=1e-6 — same estimator as
  sklearn Ridge(fit_intercept=False)).
- Exact ground: all-inputs evaluation (1024 pts/circuit);
  LP feasibility via scipy.optimize.linprog (HiGHS,
  floating-point verdicts on exact rational problems —
  graded computational evidence, not kernel proof).
- Files: run_tqf.py + results.json in temp tqf_invention/
  (uncommitted scratch). This record committed alone
  (explicit pathspec papers/tqf_invention_01.md).
