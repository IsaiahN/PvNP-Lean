# Loop bridgecoding_02: B1 oracle fragment (grounding at sufficient fuel + obstruction at frozen beta) and STOC 2026 retry

DECIDES: for BridgeInst Circ with oracleLeaf/oracleOf gates, whether
B1 tmCost grounding holds (a) via a query-node OCode coding, or is
obstructed (b) at the frozen consumed fuel; and the provenance
status of the STOC 2026 Theorem 1.1/1.2 shapes.
HOURS: one grounding/obstruction pass plus one fetch-retry pass.
PRIOR CASE: loop_bridgecoding_01 (738c0e6 lineage; commit 0c0e68c6:
B0 route-a coding, B1 oracle-free discharged, oracle fragment GAP
for the embed route at (3,6) vs (3,0)), loop_bridgetransfer_01/_02
(BridgeData B1 form), loop_bridgeinst_01/_02 (evalC accounting).
ANALOGUE: SlotIIAtom section 11 (OEvalnQ/tmCost, embed transfer),
section 28 (tm2_execute_translateCodeExt); queryFree oracle
independence (SlotIIAtom queryFree_eval_independent) used for the
prec combiner base evaluations.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
STOC 2026 theorems are conditional-external inputs only.

QUESTION (effect terms): loop_01 left `GAP_CIRCUIT_TM_GROUNDING`
open exactly on the oracle fragment, for the query-free embed
coding. Can an OCode coding that spends `.query` nodes per oracle
gate ground the oracle fragment (value and query count), at what
fuel, and is the frozen consumed fuel `bridgeBeta` itself the
obstruction for every coding?

DOMAIN CENSUS (actors: Circ with oracleLeaf k (BridgeInstShadow
:121, evalC value `O k`, queries 1, steps 1) and oracleOf c
(:133-135, value `O (if sub then 1 else 0)`, queries sub+1),
assignment code baked into programs, transported oracle; currencies
bits = fuel/beta coordinate, actions = OEvalnQ query count):

- BridgeInstShadow evalC (read here, :117-139): oracleLeaf always
  costs 1 query; oracleOf queries at index 0/1 by subvalue; iteC is
  lazy (only taken branch evaluated). costOAlg transports an
  Alg-oracle `OAlg` to the index oracle
  `fun n => OAlg (p.1, Nat.pair p.2 n)` (sister :600-601 replayed
  shape in loop_01 file).
- BridgeCodingShadow loop_01 (this file, sections 1-6): replayed
  Circ/evalC, encode/decode, evalNum primrec code, embed_tmCost,
  b1_oracleFree_discharged, b1_oracle_fragment_gap ((3,6) vs (3,0)
  for query-free embeds at branchCirc).
- SlotIIAtom (imported): OEvalnQ :506 (query node returns
  `(if O n then 1 else 0, 1)`, guards `n <= k` at fuel k+1),
  tmCost :606, queryFree_eval_independent :1101 (query-free codes
  evaluate independently of the oracle), tmCost_guard :5989.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 8 :40-42 is the load-bearing split here. At
sufficient fuel the oracle fragment was unreachable-at-budget for
the loop_01 embed coding (the queries term was in the OCode closure
via `.query` nodes and not found there); at frozen `bridgeBeta`
fuel it is underivable-in-principle for every coding (fuel-1
evaluations see only oracle bit 0, proved). Fig 6 :32: the section 7
programs are the improved instrument over the loop_01 embed (same
evalC accounting returned, now with query spending). Fig 5 :65-66:
`prog`, `fuel1_eval`, and the obstruction hypotheses are bound as
ordinary terms before the verdicts below.

## PART A(a): grounding via query-node OCode programs (sufficient fuel)

Construction (BridgeCodingShadow section 7): `prog acode c : OCode`
on input 0, assignment baked in (`constNat (bitOf acode i)` at input
leaves, `constNat_eval`), value-only output (0/1), queries counted
by `OEvalnQ`:

- `oracleLeaf k` compiles to `.comp .query (constNat k)`;
  `oracleOf c` to `.comp .query (prog acode c)` (subvalue in {0,1}
  is exactly the query index `if sub then 1 else 0`).
- Boolean combiners are prec-based one-bit programs (`notProg`,
  `andProg`, `orProg`), query-free; base fuels evaluated at the
  false oracle (closed terms) and transferred by
  `queryFree_eval_independent`, then lifted by the new
  `OEvalnQ_mono`. (`decide` cannot evaluate `OEvalnQ` even on closed
  terms in this toolchain; the kernel does not unfold it for
  `decide`, recorded here as an environment fact.)
- `prog_correct_iteFree` (kernel): for `iteFree c` (no `iteC` node),
  every index oracle `O` and assignment code `acode`, there is a
  fuel `F` with
  `OEvalnQ O F (prog acode c) 0 = some ((if (evalC O (assign acode) c).1 then 1 else 0), (evalC O (assign acode) c).2.1)`.
  Alg-oracle form is the same statement at
  `O := fun n => OAlg (p.1, Nat.pair p.2 n)`. Corollary
  `prog_tmCost_iteFree`: `tmCost O F (prog acode c) 0 = (F, evalC queries)`
  at that fuel.
- `iteC` arm is eager by construction (both branch programs run
  under the pairing code before `iteProg` selects; prec evaluates
  its base code in both arms), so lazy query exactness at `iteC` is
  NOT claimed. Concrete shape of the limitation: at `branchCirc`
  under the false oracle, evalC queries = 1 (else-branch only)
  while the eager program spends cond 1 + then-branch 5 + else 0 =
  6 queries (counted from the evalC facts of loop_01:
  branchCirc_empty (false,1,3), branchCirc_true_oracle
  (true,6,7); the eager count is structural, not a proved
  `OEvalnQ` equation for `iteProg`, which is not stated).

Which route the loop_01 (3,6) vs (3,0) obstruction blocks, exactly:
the query-free embed route only. In loop_01 section 4 the oracle is
packed INPUT data (`bitOf ocode k` at `oracleLeaf k` in evalNum),
the resulting Nat.Partrec.Code embeds to a query-free OCode, and
`embed_tmCost` forces `tmCost = (fuel, 0)` always. The section 7
OCode route avoids that specific block by spending `.query` nodes;
it is blocked instead at frozen fuel (below) and at lazy `iteC`.

Exact B1-variant form proved (section 7): there exists a fuel
`F` (sufficient, circuit-dependent) with
`tmCost O F (prog acode c) 0 = (F, (evalC O (assign acode) c).2.1)`
and value preservation in the same `OEvalnQ` evaluation, for the
ite-free fragment. Not proved: `F = bridgeBeta` (false in general,
next section), iteC query exactness.

## PART A(b): obstruction at frozen beta fuel (any coding)

Lemma `fuel1_eval` (kernel): every successful fuel-1 evaluation
`OEvalnQ O 1 code x = some (y,q)` has `x = 0`, and its result
depends on `O` only through `O 0` (transfer to any `O'` with
`O' 0 = O 0`). Reason: at fuel 1 every guard forces intermediate
inputs `<= 0`; prec/rfind recursion at fuel 0 fails, so only
index-0 queries can occur.

Theorem `no_evalPreserving_at_betaCons` (kernel): there do not
exist `encode : Alg -> OCode x Nat` and `decode : OCode x Nat -> Alg`
(satisfying, for every Alg-oracle `O` and every `p : Alg`, an
evaluation at fuel `bridgeBeta p` of the encoded code under the
transported oracle `fun n => O (decode (query, n))` returning the
evalC value (as 0/1) and query count of `p` under
`fun n => O (p.1, Nat.pair p.2 n)`). No retraction hypothesis is
needed; eval preservation at frozen beta alone is impossible.
Witness: `p = (oracleLeaf k, 0)` has `bridgeBeta p = 1`; choose two
Alg-oracles agreeing at `decode (query, 0)` but differing at the
leaf target `(oracleLeaf k, Nat.pair 0 k)` (possible for at least
one of k = 1, 2, since that point differs from their targets);
fuel-1 transfer forces equal results, eval preservation forces
different values (1 vs 0). Contradiction.

Consequence for the tmCost form: since tmCost-at-beta with eval
preservation would give exactly such evaluations
(`tmCost = (beta, q)` on success), no BridgeData-style
`tmCost`-at-frozen-beta grounding with eval preservation exists
for circuits containing `oracleLeaf` gates. Concrete instance for
the section 7 programs: `prog_oracleLeaf2_beta_gap` (kernel):
`tmCost (fun _ => true) (bridgeBeta (oracleLeaf 2, 0)) (prog 0
(oracleLeaf 2)) 0 = (1, 0)` while
`oracleCostBridge (fun _ => true) (oracleLeaf 2, 0) = (1, 1)`
(constNat guard fails at fuel 1).

## PART B: STOC 2026 primary text retry (still blocked in-room)

Retry outcomes at loop_bridgecoding_02, opened in-room:

- ACM PDF `https://dl.acm.org/doi/pdf/10.1145/3798129.3800802`:
  fetch failed again ("Unable to fetch"). ACM landing page likewise
  in loop_01.
- ECCC `https://eccc.weizmann.ac.il/report/2026/039/`: opened,
  again the maintenance page. Verbatim: "Our website is temporarily
  unavailable" / "We are in the process of updating our web servers.
  This can take several hours."
- Secondary web search confirms only the listing identity
  (Chen-Tal-Wang, STOC 2026, DOI 10.1145/3798129.3800802, cited as
  pp. 874-885 in secondary bibliographies); a secondary mirror page
  fetch also failed. No theorem text was obtained from any source.

Provenance (unchanged in kind, now explicit in the Lean file):
Theorem 1.1 (some f in E^NP has no n^{2.5-eps} THR-over-THR
circuits, same SYM-over-THR) and Theorem 1.2 (CAPP algorithm
O(2^{n-n^{O(eps)}})) are entered as USER-SUPPLIED-VERBATIM from the
dispatch (camera-ready identity DOI 10.1145/3798129.3800802,
STOC'26 pp. 874-885), NOT independently verified in-room.
`Stoc2026Thm11Hyp` (named `inENP` Prop field carrying the E^NP
caveat over the shadow size function) and `Stoc2026Thm12Hyp`
(CAPP existence over `CappTimeShape`) in BridgeCodingShadow
section 6 remain CONDITIONAL-EXTERNAL named hypotheses with our
arithmetic shadows; no proof claim, no lower-bound claim. The
section 6 header in the Lean file was updated at this loop to say
exactly this; provenance was not upgraded.

## VERDICT (per fragment)

- B1 oracle fragment, sufficient fuel, ite-free: GROUNDED
  (`prog_correct_iteFree`, `prog_tmCost_iteFree`): value and query
  preservation for const/input/oracleLeaf/notC/andC/orC/oracleOf
  circuits, Alg-oracle form by transport.
- B1 oracle fragment, iteC-containing: OPEN for exact lazy query
  counting (eager prog arm exists; lazy exactness not claimed and
  no prec/rfind combinator in our set achieves it).
- B1 tmCost-at-frozen-beta (`bridgeBeta`) with eval preservation,
  oracleLeaf fragment: OBSTRUCTED for every coding
  (`no_evalPreserving_at_betaCons` + `fuel1_eval`); concrete
  section-7 instance `prog_oracleLeaf2_beta_gap`. The loop_01
  (3,6) vs (3,0) embed mismatch is thereby sharpened: embed route
  blocked everywhere by query-count 0; any route blocked at frozen
  fuel by fuel-1 guard/index-0 dependence; query-node route
  grounded at sufficient fuel ite-free.
- B1 oracle-free fragment: discharged at betaCons (loop_01,
  unchanged). Frozen size/consumed shapes rfl (unchanged).
  Run-steps frozen form false (unchanged).
- STOC 2026: USER-SUPPLIED-VERBATIM, still not verified in-room
  (ACM/ECCC blocked again, quotes above); skeleton fields
  conditional-external only.
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/:
EXIT=0; #print axioms appended at loop_02 (OEvalnQ_mono,
constNat_eval, notProg_eval, andProg_eval, orProg_eval,
prog_correct_iteFree, prog_tmCost_iteFree,
prog_oracleLeaf2_beta_gap, fuel1_eval,
no_evalPreserving_at_betaCons) plus loop_01 list: standard trio
(propext, Classical.choice, Quot.sound) or subsets on all audited
theorems; 0 sorryAx; no native_decide (plain decide only on closed
Nat.pair facts and concrete evaluations; note `decide` cannot
unfold OEvalnQ in this toolchain, so OEvalnQ evaluations are proved
by simp/helper lemmas, not decide). Sister files
BridgeInstShadow/BridgeTransferShadow read only, not edited
(BridgeTransferShadow changed upstream in parallel at 14eaf22d;
this loop did not touch it).

Closures searched: query-node OCode programs for the full oracle
fragment ite-free (value+queries at sufficient fuel); prec combiner
evaluations via query-free transfer and mono; fuel-1 evaluation
classification over all OCode constructors; two-oracle adversary at
oracleLeaf k for k = 1, 2; concrete beta-fuel gap at oracleLeaf 2;
STOC host reachability (ACM pdf, ECCC report, secondary search).
Not closed: lazy iteC exact query counting by OCode programs;
tmCost-at-beta for oracle circuits (proved impossible with eval
preservation, so not a search gap); STOC primary text (hosts
blocked in-room at both loops).
