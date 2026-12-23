# Loop litwatch_tc0_01: literature watch update on TC0 estimator / PRG, post-watson_tc0est_01 sweep

Scope: records-only literature watch. No P=NP claim, no P!=NP claim,
no TC0 claim. HEAD at start: `e88cc297`. Dirty sister files in the
tree at start (`lean/FrontierB3bMint.lean`,
`lean/SettlementDialShadow.lean` insertions, untracked olean/buildlog)
are not this room's work and are not committed here.

DECIDES: whether any opened 2025-2026 source since the
watson_tc0est_01 sweep inhabits `SepTC0Hyp.accurate` (deterministic,
`forall d c`, size at most `n^c`, error `o(1)`, runtime
`2^{n-n^delta}` shape), or closes any sub-regime of the uninhabited
regime stated there: wires in `(n^{1+200^{-d}}, Theta(n^{c+1})]`,
all-layer TC0, `c >= 1`, `d >= 2`, plus balanced depth-2 heads at
gate count `n^c`, `c >= 2`.
HOURS: target field re-read from `papers/loop_watson_tc0est_01.md`
(section 1) and `papers/watson_learning_stability_refs.md`; web
searches on TC0 PRGs and seed lower bounds, deterministic CAPP for
depth >= 3 threshold circuits, Karchmer and Servedio-Tan learning
follow-ups, Nag TR26-167 follow-ups, Limaye probabilistic-rank
extensions, Tamaki exact-counting extensions; primary-source fetches
listed in Receipts.
PRIOR CASE: watson_tc0est_01 (14 candidates, closest HHTT wires,
Limaye bottom-layer, Qin depth-2 balance), dial_01/09/11 banked
records. Per-candidate verdicts below are never averaged.
ANALOGUE: dial_09 dispositions; watson_tc0est_01 regime (G1)-(G5).
LIMIT: opened sources only; search-result snippets are labelled
SEARCH-TEXT and never cited as opened papers. Fetch failures are
recorded verbatim in Receipts.

## 1. NEW CANDIDATES (opened quotes; math notation flattened where the fetch flattened it)

### N1. Chen-Tal-Wang, STOC 2026 / ECCC TR26-039 (2026) - RESTRICTED (depth two, XOR-of-two wrapper, gate exponent below 2.5)

Opened quote (author slides PDF downloaded and text-extracted this
room, wyc908.github.io/CTW26-slides.pdf): "Our Result: E^NP not in
n^{2.5-eps}-size-THR o THR via designing an algorithm for
n^{2.5-eps}-size- (XOR)2 o THR o THR -CAPP". The same slides define
the task (CAPP): "Output: Estimate the fraction of inputs in
{0,1}^n that outputs 1", "Error: +/-o(1) (arbitrarily small
constant)", "Non-trivial: runs in deterministic 2^n/n^{omega(1)}
time for n-input poly(n)-size circuits". Exact restriction terms:
(i) depth exactly two (THR o THR), never depth >= 3; (ii) the
estimated object is the XOR of TWO such circuits, not a single
circuit as `accurate` quantifies; (iii) each component has gate
count `O(n^{2.5-eps})`. The exact runtime exponent
`2^{n-n^{Omega(eps)}}` appears only in SEARCH-TEXT (ACM STOC 2026
and ECCC snippets); the ECCC full text fetch failed this room
(Receipts), so the `Tc0RuntimeShape` fit is NOT established from an
opened source here: the opened slides state only the
`2^n/n^{omega(1)}` non-triviality bar, which is weaker than the
`2^{n-n^delta}` shape. Verdict: RESTRICTED. This is nonetheless a
genuine advance over C8/C4 of the prior sweep inside depth two:
no balance parameter and no sub-quadratic gate cap (gate exponent
up to 2.5, wrapper form).

### N2. Nag, ECCC TR26-167 (2026), Zenodo v3 record 23425215 - RESTRICTED (depth two, wires at most n^3/polylog)

Opened quote (Zenodo record description, fetched this room): "no
SYM o THR circuit with at most b_S n^3/log^10 n wires and no
THR o THR circuit with at most b_T n^3/log^12 n wires has agreement
at least 1/2 + n^{-c} with it. The gates may have arbitrary real
weights." and "The proof develops a deterministic
circuit-acceptance-probability algorithm that charges only the
bottom gates touching a restricted set of live variables". Exact
restriction terms: depth exactly two; wire cap `n^3/polylog n`;
the paper's headline is a lower bound (no agreement), and the
CAPP algorithm is internal to the proof at the same wire cap.
Parameters of the internal AND-of-at-most-4 CAPP wrapper were
SEARCH-TEXT only this room (ECCC PDF fetch failed, Receipts) and
are not relied on. Verdict: RESTRICTED (depth two + wire cap).
This is NOT a depth-d estimator: the supplier map's phrase
"wire-charged depth-d extension" in
`watson_learning_stability_refs.md` is corrected here against the
opened Zenodo text: the class is depth-two SYM o THR and
THR o THR.

### N3. Nag, Wire-Correlation Tradeoffs at Exponent 7/2, Zenodo Nov 2026 v2 - RESTRICTED (depth two, wires n^{7/2}/polylog, advantage tradeoff)

Opened quote (Zenodo record 23925761 description, fetched):
"every THR o THR circuit with at most A_T n^{7/2}/L^{K_T} wires,
and every SYM o THR circuit with at most A_S n^{7/2}/L^{K_S} wires,
agrees with the language on less than a 1/2 + L^{-c} fraction of
inputs", with `K_T > 5+2c`, `K_S > 4+2c`, `L = ceil(log2(n+2))`;
"endpoint powers L^5, L^4 at constant advantage with suitably
small positive coefficients". Exact restriction terms: depth
exactly two; wire cap `n^{7/2}/polylog n`; advantage is
`L^{-c}` (inverse-polylog), traded against the denominator.
Headline is again a correlation lower bound; the deterministic
counting machinery is internal. Verdict: RESTRICTED (depth two +
wire-advantage tradeoff). Follow-up status: this is the TR26-167
extension listed on the ECCC page (SEARCH-TEXT for the ECCC
listing itself; the Zenodo record above is opened).

### N4. Nag, Near-Cubic Gate and Near-Quartic Wire Lower Bounds for SYM o THR, Zenodo Nov 2026 - RESTRICTED (depth two SYM o THR only, pairs, sub-shape runtime)

Opened quote (Zenodo record 23899748 description, fetched): "We
prove that a language in E^NP requires n^4/polylog n wires to be
computed by SYM o THR circuits" and "We give a certified counting
algorithm for pairs of such circuits that runs in time
2^n/n^{Omega(log log n)} below the wire cap". Exact restriction
terms: (i) SYM o THR only (not THR o THR); (ii) counting for PAIRS
of circuits, not a single-circuit estimate; (iii) the stated
saving `n^{Omega(log log n)}` in the denominator is below the
`n^delta` exponent saving of `Tc0RuntimeShape` as stated.
Verdict: RESTRICTED (depth two, SYM head, pair form).

### N5. Chen-Fatehpuria-Patel-Servedio, arXiv:2609.18166 (2026) - DOES-NOT-APPLY (randomized online oracle learning)

Opened quotes (arXiv abstract and HTML Theorem 1, fetched and
grepped this room): the problem is "learning depth-three circuits
in the mistake-bound model of (realizable) online learning";
Theorem 1: "there is a constant c_gamma > 0 and a randomized online
mistake-bound learning algorithm such that for any target function
F computed by a depth-three circuit of size at most n^gamma, with
probability at least 1-O(1/n) the algorithm learns F in time at
most 2^{n-c_gamma n}". Scrutiny: the input to the algorithm is an
adversarial example stream with oracle labels, not a circuit
description; the output is a learned hypothesis, not an estimate
of `acceptProb C`; the algorithm is randomized. Each point alone
is fatal to the deterministic white-box `accurate` field, before
any gate-basis question. The linear saving `c_gamma n` is stronger
than the `n^delta` shape and is irrelevant under the model
mismatch. This is a Servedio-Tan (ST17) follow-up inside the AC0
depth-3 learning lineage, not a TC0 estimator. Verdict:
DOES-NOT-APPLY (randomized + oracle + different output).

### N6. Karchmer, ALT 2024 (PMLR 237:654-682) and arXiv:2311.06690v2 (18 Dec 2026) - DOES-NOT-APPLY (membership-query oracle, randomized, sublinear gate budget)

Opened quotes (PMLR page and arXiv abstract, both fetched):
"An agnostic learning algorithm for circuits consisting of at most
n^0.99 gates, which can each be any function computable by a
sublogarithmic degree k polynomial threshold function (the depth
of the circuit is bounded only by size). This algorithm runs in
time 2^{n-s(n)} for s(n) approximately n/(k+1)"; v2 continues:
"1 <= k <= (log n)^0.99 and s(n) = (1-o(1))n/(k+1), even for
additive error 2^{-n^0.99} in correlation and success probability
2/3". Exact mismatch terms: (i) membership queries to the target
(oracle access), not white-box circuit input; (ii) randomized
success 2/3; (iii) gate budget `n^0.99`, below `n^c` for every
`c >= 1`. The runtime saving is linear in `n` and would fit the
shape, but the model does not. Verdict: DOES-NOT-APPLY. No newer
Karchmer follow-up was opened this room (searches returned only
this v2 and the 2024 ITCS paper, N7).

### N7. Karchmer, ITCS 2024 (LIPIcs.ITCS.2024.68) - DOES-NOT-APPLY (distributional PAC relaxation, depth-2 majority)

Opened quote (DROPS abstract, fetched): "new distributional
PAC-learning algorithms for depth-2 majority circuits, polytopes
and DNFs over natural target distributions", in a model that is
"an average-case relaxation of Valiant's PAC model", using "only
random examples". Exact mismatch terms: example-oracle input
(random examples from an unknown target), distributional
relaxation of the learning guarantee, and depth-two majority
only. No white-box acceptance estimate is produced. Verdict:
DOES-NOT-APPLY.

### N8. Limaye-Srinivasan-Srinivasan follow-up check (MFCS 2025 = C7) - no extension opened; restriction persists with the barrier stated inside the paper

Searches this room for probabilistic-rank extensions beyond
degree 3 (2025-2026, arXiv/ECCC) returned no new opened candidate.
The MFCS 2025 DROPS HTML (opened this room) states the barrier
explicitly, Remark 2: "our result does not work for d-PTFs for
d >= 4 is that the analogous decomposition yields a decomposition
with m >= n^2 terms, and the probabilistic degree of the Majority
function on m variables is Omega(m). Thus, we only get a polynomial
of degree Omega(n)... It is an interesting open problem to see if
any non-trivial upper bounds can be obtained for the probabilistic
rank of PTFs of larger degree." (flattened). The older randomized
sparse-PTF result of Bajpai et al. (Algorithmica 2022, in the
opened Limaye bibliography) was located only as SEARCH-TEXT this
room and is not relied on. Verdict: SEARCH-NEGATIVE for a
2025-2026 extension; C7 restriction (single bottom 3-PTF layer
under ACC0) stands unchanged.

### N9. Tamaki (Springer 2025 = C8) extension check - no new opened extension theorem; depth-two restriction persists

Opened quote (Springer chapter HTML, fetched this room, Theorem 1
and section 1.1): "a deterministic algorithm that, given a depth 2
circuit C with n variables and m gates, where each gate is either
symmetric or linear threshold, runs in time
2^{n-Omega((n/(sqrt(m) poly(log n)))^c)} and counts the number of
satisfying assignments for C", and "Our algorithm can be
generalized to handle bounded depth layered circuits, where each
layer consists of either AND/OR/XOR gates or symmetric and linear
threshold gates and the fan-in of symmetric and linear threshold
gates satisfies some condition". Scrutiny: the generalization is
a remark with an unnamed fan-in condition and no runtime stated
in the opened text; it is not an extension theorem at depth >= 3
for all-threshold composition. The depth-2 gate frontier has
since moved by N1/N3 (gate exponent 2.5 in XOR-of-two form, wire
exponent 7/2 in tradeoff form), still at depth two. Verdict:
RESTRICTED persists (depth two, `m = O(n^2/log^b n)` for the
stated super-polynomial saving).

### N10. Zhou-Li, ScaleShift, arXiv:2612.00239 (2026) - DOES-NOT-APPLY (parity wire lower bound, not an estimator)

Opened quote (arXiv abstract, fetched): "Combining ScaleShift
with skip-wire cancellation and hypercube edge slicing yields wire
exponent 32/19 at depth two, super-linear wires up to doubly
logarithmic depth, a 4/3 boost in gate exponents". The statement
concerns lower bounds on wire complexity for computing parity in
threshold circuits. No deterministic acceptance estimator is
stated. Verdict: DOES-NOT-APPLY (lower-bound object is parity
wire complexity, not `acceptProb`).

### N11. PRG / seed lower-bound sweep - no new opened TC0 PRG beyond wire-bounded, no new opened TC0 seed lower bound

Opened quote (Kumar ITCS 2025 arXiv HTML, downloaded and grepped
this room, section 1.1): "the current best PRG of Hatami, Hoza,
Tal, and Tell which (2^{-n^delta})-fools size-O(n^{1+delta}) TC0
circuits have seed length O(n^{1-delta})" (January 2025). Searches
this room (2025-2026 arXiv/ECCC/author pages) found: no opened
source with seed `o(n)` for general size-`n^c` TC0 at any fixed
`d >= 2`, `c >= 1`; no opened seed-length lower bound `Omega(n)`
for general TC0 (consistent with the correction already banked in
`watson_learning_stability_refs.md`: no published Omega(n) seed
lower bound for general TC0, no lower bound even at size `n^1.1`
LTF). Seed lower bounds found for INW/ROBP generators
(APPROX/RANDOM 2025, ECCC TR26-184) are SEARCH-TEXT only and
concern branching programs, a model mismatch; not relied on. No
depth-3 extension of the Qin et al. thresholds-of-halfspaces PRG
(prior sweep C4) was opened; the only hits were SEARCH-TEXT
restating C4. Verdict: PRG gap unchanged; HHTT wire-bounded
survivor remains the banked state.

## 2. VERDICT TABLE

| # | Candidate (venue, year) | Exact class / model | Deterministic? | Runtime as opened | Verdict vs SepTC0Hyp.accurate |
|---|---|---|---|---|---|
| N1 | Chen-Tal-Wang, STOC 2026 | XOR-of-2 o THR o THR, gates O(n^{2.5-eps}) each | yes (slides) | 2^n/n^{omega(1)} bar (slides); exact exponent SEARCH-TEXT | RESTRICTED (depth two, XOR wrapper, gate exponent < 2.5) |
| N2 | Nag TR26-167, 2026 | SYM o THR / THR o THR, wires n^3/polylog | internal CAPP deterministic (abstract) | not stated in opened abstract | RESTRICTED (depth two, wire cap) |
| N3 | Nag 7/2, Zenodo 2026 | THR o THR / SYM o THR, wires n^{7/2}/polylog | internal counting (record) | tradeoff form | RESTRICTED (depth two, wire-advantage tradeoff) |
| N4 | Nag near-quartic, Zenodo 2026 | SYM o THR, wires n^4/polylog, pairs | certified counting (record) | 2^n/n^{Omega(log log n)} | RESTRICTED (depth two, SYM head, pair form, sub-shape saving) |
| N5 | Chen et al., arXiv:2609.18166, 2026 | depth-3 circuits size n^gamma (ST17 lineage) | NO (randomized, online oracle) | 2^{n-c_gamma n} | DOES-NOT-APPLY (model) |
| N6 | Karchmer, ALT 2024 / arXiv v2 2026 | circuits of at most n^0.99 sublog-degree PTF gates | NO (membership queries, success 2/3) | 2^{n-s(n)}, s(n) approx n/(k+1) | DOES-NOT-APPLY (model + gate budget) |
| N7 | Karchmer, ITCS 2024 | depth-2 majority, distributional PAC | NO (random examples) | distributional model | DOES-NOT-APPLY (model) |
| N8 | Limaye et al. extension search | ACC0 o 3-PTF (unchanged) | yes (MFCS25) | O*(2^{n-n^{eps(d)}}) | no new candidate; d >= 4 open inside paper |
| N9 | Tamaki, Springer 2025 | depth-2 SYM/THR, m gates | yes | 2^{n-Omega((n/(sqrt(m) polylog n))^a)} | RESTRICTED persists; generalization is an unnamed-condition remark |
| N10 | Zhou-Li, arXiv:2612.00239, 2026 | parity wire complexity, threshold circuits | n/a (lower bound) | n/a | DOES-NOT-APPLY (no estimator) |
| N11 | TC0 PRG / seed-LB sweep | general TC0 | n/a | n/a | no new opened result; HHTT survivor stands |

INHABITS-GENERAL hits: none. Closest candidates scrutinized
individually: N1 fails on depth (exactly two), wrapper form
(XOR of two), and gate exponent (below 2.5), and its exact
runtime exponent is not opened this room; N2/N3 fail on depth
(exactly two) and wire cap; N5/N6 fail on determinism and input
model before any class question. No averaging across candidates
was used.

## 3. GAP UPDATE (diff against watson_tc0est_01 regime)

Prior regime (watson_tc0est_01 section 4): (G1) general wires
`(n^{1+200^{-d}}, Theta(n^{c+1})]` at every fixed `d >= 2`,
`c >= 1`; (G2) depth >= 3 all-layer threshold composition;
(G3) depth two at general polynomial size and balanced head,
uninhabited for gate count `n^c`, `c >= 2` except small-kappa /
sub-quadratic restrictions; (G4) THR-gate-budget spillover;
(G5) determinism itself.

After this sweep, restated exactly:

(G1 unchanged) Every fixed `d >= 3` and `c >= 1`: depth-d
threshold circuits of size at most `n^c` with wire count in
`(n^{1+200^{-d}}, Theta(n^{c+1})]` remain without a deterministic
`o(1)` estimator in opened literature. N1-N4 are depth-two only;
N11 leaves the HHTT wire cap as the only general-depth PRG route.

(G2 unchanged) Depth >= 3 with threshold gates at more than one
layer: no opened result. N5 learns depth-three circuits in the
ST17 online model (randomized, oracle); it is not a TC0 counting
algorithm and does not touch all-layer threshold composition.

(G3 narrowed, partially closed) Depth two is now subdivided by
opened 2026 results, where the prior sweep had only
sub-quadratic gates (Tamaki C8) and small-kappa balance (Qin C4):
- Gate form: deterministic CAPP with error `o(1)` for XOR of two
  THR o THR circuits with `O(n^{2.5-eps})` gates each (N1, opened
  slides; exact runtime exponent SEARCH-TEXT).
- Wire form: deterministic counting machinery behind correlation
  bounds at wires `n^3/polylog n` (N2), `n^{7/2}/polylog n` with
  inverse-polylog advantage (N3), and `n^4/polylog n` for
  SYM o THR pairs with a sub-shape saving (N4).
Remaining depth-2 gap: single (unwrapped) THR o THR circuits at
gate exponent `c >= 2.5`, wires above `n^{7/2}/polylog n`
(THR o THR) or above `n^4/polylog n` (SYM o THR), and balanced
heads at gate exponent `c > 2.5`. The balanced-head obstruction
from C4 (seed superlinear at `kappa = Theta(m)`) is bypassed at
depth two only up to the N1/N3 caps, by counting rather than PRG.

(G4 unchanged) AC0 with more than `n^.49` THR gates, and gate
budgets at or above `n^1` in oracle learning (N6 caps at
`n^0.99` gates with queries), remain outside every opened result.

(G5 unchanged, sharpened) Every new polynomial-saving algorithm
found is either depth-two counting (N1-N4), randomized/oracle
learning (N5, N6, N7), or a lower bound with no estimator (N10).
Limaye degree `d >= 4` probabilistic rank is stated open inside
the opened MFCS 2025 text (N8). Tamaki bounded-depth
generalization remains an unnamed-condition remark (N9).

Diff summary: one sub-regime narrowed (depth two, gate exponent
below 2.5 in XOR-of-two form; wires below 3/polylog in
correlation form). No sub-regime of (G1), (G2), (G4), (G5) closed.
INHABITS-GENERAL: still none.

## 4. DOPPLER FIELDS

Counting rule (same as watson_tc0est_01): N = number of distinct
named accurate-field obstruction terms (forall d c,
deterministic, uniform, single-circuit estimate, size at most
n^c, runtime in Tc0RuntimeShape). Terms refined but not replaced
count once.

- N_before (watson_tc0est_01 after): 10 terms - (i) wire-budget
  term vs Theta(n^{c+1}); (ii) fixed-d degeneration term;
  (iii) deterministic-uniform-construction term; (iv)
  small-bias/independence refusal term; (v) GC0(log m) gate-class
  term; (vi) THR-gate-budget n^.49 term; (vii) depth-two-only
  term; (viii) balance kappa term; (ix) bottom-layer ACC0 o 3-PTF
  term; (x) model/promise combined term (Gaussian, arithmetic,
  quantified-promise sub-terms).
- N_after (this sweep): 12 terms - (i)-(x) as before, with (vii)
  subdivided (gate exponent 2.5 XOR-of-two form; wire caps
  n^3/polylog, n^{7/2}/polylog tradeoff, n^4/polylog SYM-pair
  form) and (x) gaining named sub-terms (online oracle N5,
  membership-query oracle N6, distributional PAC N7), plus two
  new terms: (xi) wrapper-form term (XOR-of-two / pair /
  conjunction forms vs the single-circuit accurate field, N1,
  N4); (xii) lower-bound-internal runtime-shape term (savings
  2^n/n^{omega(1)} and 2^n/n^{Omega(log log n)} are below the
  n^delta shape as opened; N1 exact exponent not opened, N4
  stated saving sub-shape).
- Net: +2 spawned (xi, xii); 0 closed in the general regime;
  1 sub-regime narrowed at depth two (G3); zoom depth +1 (inside
  depth two: gates vs wires vs wrapper form); error_named yes
  (exact failing terms: depth = 2 in N1-N4 and N7; wrapper form
  in N1, N4; gate exponent cap 2.5-eps in N1; wire cap
  n^{7/2}/polylog in N3; randomized oracle input in N5, N6, N7;
  gate budget n^0.99 in N6; degree >= 4 open in N8).
- ETA: undefined (general-regime closure rate remains 0; no
  INHABITS-GENERAL candidate found).

## STOP

No opened 2025-2026 source inhabits `SepTC0Hyp.accurate` in the
general regime, and no opened source gives a TC0 PRG with seed
`o(n)` for general size `n^c`, or a new seed lower bound for
general TC0. The 2026 advance is concentrated at depth two:
Chen-Tal-Wang CAPP for XOR-of-two `n^{2.5-eps}`-gate THR o THR
(N1, exact runtime exponent SEARCH-TEXT this room) and Nag's
wire-charged depth-two correlation bounds at `n^3/polylog`,
`n^{7/2}/polylog` tradeoff, and `n^4/polylog` SYM o THR pair
counting (N2-N4). Depth >= 3 all-layer threshold estimation,
the general wire regime `(n^{1+200^{-d}}, Theta(n^{c+1})]` at
`d >= 3`, and deterministic (non-oracle) learning-to-estimation
bridges remain uninhabited in opened literature. No Lean
skeleton was written: no found result has the `forall d c` +
size-guard accurate-field shape without an extra restriction
term (records-only per brief). No P=NP or P!=NP claim.

## Receipts

- HEAD at start `e88cc297`; this commit adds only
  `papers/loop_litwatch_tc0_01.md` (sister dirty files untouched).
- Opened sources fetched this room (text actually returned and
  used): CTW26 author slides PDF (wyc908.github.io, downloaded
  3,035,980 bytes and text-extracted; CAPP definition and
  n^{2.5-eps} XOR-of-two algorithm quotes); Nag TR26-167 Zenodo
  v3 record 23425215 (description quoted); Nag 7/2 Zenodo record
  23925761 (description quoted); Nag near-quartic Zenodo record
  23899748 (description quoted); arXiv:2609.18166 abstract page
  plus HTML downloaded and grepped (Theorem 1 quoted);
  arXiv:2311.06690 abstract (v2, 18 Dec 2026) and PMLR 237
  proceedings page (both quoted); DROPS LIPIcs.ITCS.2024.68
  abstract (quoted); DROPS MFCS 2025 Limaye HTML (Remark 2 and
  Theorem 1 informal quoted); Springer chapter HTML
  10.1007/978-981-96-0668-9_20 (Theorem 1 and generalization
  sentence quoted in full text); arXiv:2612.00239 abstract
  (quoted); Kumar ITCS 2025 arXiv HTML downloaded and grepped
  (section 1.1 current-best sentence quoted).
- Fetch failures recorded: `eccc.weizmann.ac.il/report/2026/039`
  and `eccc.weizmann.ac.il/report/2026/167` pages and both
  `/download` PDFs returned the Weizmann Institute maintenance
  page ("Our website is temporarily unavailable") via webfetch
  and via curl (identical 33,170-byte HTML files, not PDFs).
  Consequences: CTW Theorem 1.2 exact runtime exponent and Nag
  AND-of-at-most-4 CAPP parameters are SEARCH-TEXT only in this
  record and are not relied on for any verdict; N1/N2 verdicts
  rest on the opened slides and Zenodo records above. ACM STOC
  2026 landing page was not opened (search snippet only).
- SEARCH-TEXT items (never cited as opened): CTW runtime
  `2^{n-n^{Omega(eps)}}` (ACM/ECCC snippets); Nag extension
  listing on the ECCC page; Bajpai et al. Algorithmica 2022
  randomized sparse-PTF abstract; INW/ROBP seed lower bounds
  (APPROX/RANDOM 2025, TR26-184); any depth-3 Qin thresholds-of-
  halfspaces extension; frontier summaries on third-party pages.
- Build: none (records-only room; no Lean file written, so no
  wrapper build to run).
