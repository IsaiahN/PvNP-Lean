# Loop settlement_dial_16: equivalence web consolidation + census M1–M8 sweep (15 rounds collapsed to one general field)

Scope: Tier C frontier link, consolidation round. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried throughout.
HEAD at start: dial_15 `72e976d5`, clean for our files.

DECIDES: (1) implication DAG among all banked accurate-fields
(§§1–21), kernel-proved in §22; (2) per-target disposition for
census M1–M8 (quoted verbatim from
loop_settlement_census_01.md:101-108). HOURS: census re-read,
signature audit of §§8–21, one kernel build. PRIOR: dial_01–15
(all survivors restricted-class; general estimator open).

## 1. EQUIVALENCE WEB (kernel §22, EXIT=0)

General forms — all equivalent to `SepTC0Hyp` at skeleton
(field) grade, both directions discharged:
- WhiteBoxSupport (§17): `nonempty_whiteBox_iff_sepTC0Hyp`
  (forward `sepTC0Hyp_of_whiteBoxSupport` banked dial_11;
  reverse `whiteBoxSupport_of_sepTC0Hyp` new §22, supportSize
  field instantiated 0 — the skeleton field does not encode
  estimate-as-support-average semantics; that link is the
  dial_11 normal-form assumption, named there).
- PatternRealization (§18): `nonempty_pattern_iff_sepTC0Hyp`
  (reverse: patterns:=1, search:=runtime, counting:=0).
- Meta (§19): `nonempty_meta_iff_sepTC0Hyp` (reverse: all
  method costs 0, overhead:=runtime).
- DepthReduction (§21, identity-approximant specialization
  CircD2:=CircD): `nonempty_depthReduction_of_sepTC0Hyp`
  (approx:=id, errA:=0, constrRuntime:=0) and converse
  `nonempty_sepTC0Hyp_of_depthReduction` (length-preservation
  hypothesis argument, banked `sepTC0Hyp_of_depthReduction`).
Restricted classes — strictly below general (SepTC0Hyp ⇒ each,
constructions discharged; reverse false off-class, warrants
in banked papers):
- SepTC0Hyp ⇒ AccMajEstimatorHyp(§8 disjoint, banked),
  AccMajGenEstimatorHyp(§9 indep, banked),
  AccMajSharedEstimatorHyp(§10, banked),
  AccMajSummaryEstimatorHyp(§11), AccMajProfileEstimatorHyp(§12),
  PrgTc0EstimatorHyp(§15 wire-bounded),
  WireTruncEstimatorHyp(§16 decay) — last four new §22
  (`*_of_sepTC0Hyp`, guard dropped).
- Restricted ⇒ general: FALSE for every restricted field
  (counterexamples: disjoint/indep/shared accurate fields off-
  class — dial_03 shared-block bias 5/16; summary/profile
  accurate fields at generic reads — dial_06 profiles=2^s;
  wire-bounded — dial_09 wires Θ(n^{c+1}) outside budget;
  decay-truncation — dial_10 Maj flip 1/2; depth-2 moment —
  dial_14 depth≥3 recurrence).
- Among restricted: banked implication constructions
  Gen(indep)⇒disjoint-bundle (`accMajEstimator_of_accMajGenEstimator`),
  Shared⇒Gen under bounded⇒indep
  (`accMajSharedEstimator_of_accMajGenEstimator`),
  Summary⇒Shared (`accMajSharedEstimator_of_summary`),
  Profile⇒Shared (`accMajSharedEstimator_of_profile`),
  Summary⇒Profile under guard implication
  (`accMajProfileEstimator_of_summary`, dial_13 §13).
Consolidation statement (exact scope): at skeleton grade the
general estimator problem is a *single* field up to the
discharged transports above — `SepTC0Hyp.accurate` ≡
white-box/pattern/meta/depth-reduction accurate fields
(Nonempty iffs §22). The routes differ only in *which
restricted classes their accuracy fields are inhabited on*
(banked survivors) and in their refused general instances
(banked counterexamples). No new mathematical content is
claimed by the equivalences; their value is the collapse:
any future candidate inhabiting any one general accurate
field inhabits all of them (via §22 constructions), and any
refutation of one general form (e.g. dial_13 meta-selection
refusal at the *cost* level) must be rechecked against this
web before being read as a refutation of the accurate field
itself (dial_13 refutes the meta *cost bound*, not accuracy).

## 2. CENSUS M-TARGETS SWEEP (verbatim quotes, dispositions)

M1 "General CircuitSAT nontrivial speedup | Algorithm for
poly-size general circuits in time O(2^n / n^c), c > 0, with
runtime proof (Williams Theorem 2.1 hypothesis,
loop_algorithmic_method.md line 95)" — disposition **(c)
still-open, with concrete ground test**: any candidate SAT
speedup must first be exponent-fitted on the dial_13
random-subset Maj family instances (SAT search over
random-subset Maj gates: primal-graph treewidth Θ(n) ⇒
DPLL/frontier search ≥2^{Ω(n)} by dial_13 DP-state term);
test = measured leaf/state count vs 2^n/n^c fit at
n=30..60 on that family; failing term is the treewidth
state count. Named: `MissingLemma_CircuitSATSpeedupHyp`.
Relation: M1 ⇒ estimator-adjacent separation via Williams
transfer (census L5 scope), not itself an accurate field.

M2 "NEXP-to-NP transfer / magnification | Lemma moving a
hard language from the diagonalized big class down to NP
(loop_algorithmic_method.md L6 line 126)" — disposition
**(c) still-open, barrier pre-test specified**: candidate
transfer T must pass the census's own pre-test ("any claimed
transfer must first yield NEXP notin P/poly") without
assuming it. Concrete test for this room: instantiate T's
schema with dial_09's SepTc0Wire (wire-bounded estimator +
named transfer): check whether the composed statement
strengthens to a P/poly-grade separation or stalls at
wire-bounded TC0 grade (expected stall term: wire budget
n^{1+δ(d)} vs P/poly size n^c). Named:
`MissingLemma_NexpNpTransferHyp`. No candidate T attempted
here beyond this test specification.

M3 "Depth >= 3 TC0 estimator (Tier B mechanism extension)" —
disposition **(a) attempted, rounds 1–15**: accurate field
open; survivors restricted only (dial_02 disjoint, dial_03
indep, dial_04/05 shared/summary, dial_06 profile, dial_09
wire-bounded PRG, dial_10 decay-truncation, dial_14 depth-2
moment); general refusals banked per family (dial_01–15
records). Remaining field: `SepTC0Hyp.accurate` (≡ all
general forms by §1 web).

M4 "ACC0 with majority gates at depth > 2 (TC0 manufacture
continuation)" — disposition **(a) attempted**: restricted
survivors dial_02–06 as above; general ACC0[MAJ] refused
dial_03 (shared-block bias →5/16, Cov 0.077148).

M5 "Proof-complexity: Extended Frege route | EF + w^k(f) not
p-bounded AND w^k_n(f) tautological for a concrete polytime
f, giving SAT_n notin Circuit[n^{eps k}] for infinitely many
n (Pich-Santhanam Theorem 1, room_ao_proof_complexity.md
line 129)" — disposition **(c) still-open, with worked
ground-test failure**: first ground test per census is
"prove or refute the tautology premise for one concrete f".
Worked instance: f = PHP_{n+1}^n (pigeonhole) fails conjunct
(i) — PHP has polynomial-size EF proofs (classical Cook
simulation of Frege/branching proofs in EF), so w^EF(PHP) is
p-bounded: candidate f=PHP refuted by exact term
"EF proof size poly(n) for PHP" (recorded here as the test
outcome for that choice; no new literature claim beyond the
standard PHP-in-EF fact as cited in room_ao record).
Surviving candidates must be f with no poly EF proof known —
none opened. Named: `MissingLemma_EFWitnessHyp` (both
conjuncts verbatim).

M6 "Proof-complexity: Cook-Reckhow forall discharge |
Lower bound against EVERY propositional proof system
(Cook-Reckhow Theorem 2.1 iff, room_ao_proof_complexity.md
line 83), giving NP != coNP hence P != NP (line 87 there)" —
disposition **(c) still-open, simulation-survival pre-test
specified**: test = take any single-system candidate lower
bound (e.g. an EF lower-bound attempt from M5) and check it
survives p-simulation by a second system on a toy family
(PHP: EF poly proofs already kill EF-specific bounds there —
M5 test; random 3CNF tautologies: check candidate bound
against known resolution/PC upper bounds in the simulating
system). A candidate failing survival on PHP/random-CNF toy
families is refused at pre-test, before any forall work.
Named: `MissingLemma_CookReckhowForallHyp`.

M7 "Route A verified polytime SAT object | RouteAObject
fields (Section 1.1) in the skeleton, plus
CookLevinTransferHyp and TM2TranslationHyp instances" —
disposition **(c) still-open; strictly stronger than M1**
(a RouteAObject instance yields an M1-class speedup as
corollary — polytime SAT ⇒ O(2^n/n^c) for every c — relation
stated, not an equivalence). Concrete test (census's own):
state polyFuel exponent k *before* the check, then decide-
check correctness + Clocked on all encodings up to a named
length N; refutation is by a named length where fuel clips.
No candidate code attempted in this room. Named fields are
the census skeleton's (`RouteAObject`, `CookLevinTransferHyp`,
`TM2TranslationHyp`).

M8 "Model translation at polytime grade |
TM2TranslationHyp instance: polytime-preserving
TM2-to-OCode simulation (repo bridge currently conditional,
SlotIIAtom section 32 form)" — disposition **(c) still-open,
overhead test specified**: take the banked
tm2_execute_translateCodeExt route, impose an explicit
overhead bound field (exponent e), and test on a concrete
program family parameterized by input length (e.g. identity/
copy programs of length ℓ): first failure term = any
superpolynomial overhead factor measured against ℓ^e.
Named: `MissingLemma_TM2TranslationHyp` (census skeleton
name `TM2TranslationHyp`).

## 3. EXHAUSTION STATEMENT (record-scope, not a theorem)

Estimator-form strata exhausted across dial_01–16 (each with
banked survivor-on-restricted-class or exact refusal):
restrictions/potentials (gen_01–03), counting/MITM, Fourier/
rank pivots, polynomial/sign-rank (dial_01), Hamming-star
partitions (dial_01/02/06/13 classifications), algebraic
composition (dial_01), ACC0[MAJ] DP family (dial_02–06),
correlated/shared/summary/profile DP (dial_04–06,13),
Gaussian/moments (dial_08,14), inclusion-exclusion (dial_08),
PRG/small-bias (dial_09), L2 composition (dial_09),
wire-truncation (dial_10), white-box supports (dial_11),
pattern realization (dial_12), meta-selection (dial_13),
overlap-Gaussian/moment depth-2 (dial_14), depth-reduction
(dial_15), equivalence web (dial_16 §1). Genuinely-new
stratum candidates remaining: none identified *within
estimator-form space*; the remaining open terms are the
single general accurate field (§1 web), the named transfer
fields, and M1/M2/M5/M6/M7/M8 fields above. New strata would
need to be estimator forms not factoring through any banked
accurate field — by §1 web that means a form whose accuracy
does not transport to SepTC0Hyp, i.e. a genuinely different
estimator semantics (e.g. circuit-analysis lower-bound
methods rather than acceptance estimators); none is proposed
with a ground test this round.

## DOPPLER

Cluster: consolidation terms. N_before 15 ESTIMATE (one per
manufacture round's surviving/refused term, dossier count);
N_after 3 ESTIMATE (general accurate field ≡ web; transfer
fields bundle; M1/M2/M5/M6/M7/M8 open fields bundle — counted
as one cluster term each at dossier grade); net +12 by count
(15 round terms collapse to 3 named terms via §1 web + §2
sweep — the collapse is the round's product, stated as
instrument reading); zoom depth +1 (dossier level);
error_named yes (web scope caveats: skeleton-grade fields do
not encode method semantics — §1). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §22 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (110 incl. thirteen new §22
  prints) subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `72e976d5` (dial_15); sister commit `f3bf95a6`
  landed during the loop (finish-check); our files only here.
- Numerics: none new this round (consolidation; all quoted
  values are banked recomputations from dial_01–15 receipts).
  Census M1–M8 quotes re-read verbatim from
  loop_settlement_census_01.md:101-108 this room.
