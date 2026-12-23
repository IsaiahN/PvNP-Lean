# Loop frontierb3b_mint_10: hsupp|J routes, squared-growth relations, collective procedure

DECIDES: (1) hsupp restricted to J — discharge routes and
exact paper-parameter gap; (2) squared-growth at abstract
MintHypD sequences — relations needed, entailment refuted;
(3) lemma53 collective mechanism — procedure, correctness,
choice-enumeration cost and collision criterion.
HOURS: three staged Lean builds via the serialized slot,
this record, pathspec commits.
PRIOR CASE: mint_09 (5af85b55): hsupp universal refuted,
joint existence over J, squared-growth at paper sequences,
collective cost model + saving shape.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim.

HEAD at room start: 5af85b55 (mint_09 tip), checked via git
log. Builds via wrapper (owner frontierb3b-mint), EXIT=0 per
stage, standard trio, 0 sorryAx. (Stage 26 was first
inserted with literal `\n` bytes and re-inserted cleanly;
one build exceeded the 600s foreground cap and completed
in background EXIT=0 — recorded for audit trail.)

## STAGE 1: HSUPP|J DISCHARGE ROUTES (DISCHARGED, gap exact)

Commit 561646f4.
- Support-size route DISCHARGED
  (`suppOutsideCount_ge_of_support_ge`, `hsupp_of_support_ge`):
  if every hidden gate has `|suppAll g| ≥ m0 + k`, every
  `k`-partition has outside support `≥ m0`; J =
  powersetCard k univ works, no restriction, no density.
- Counting route DISCHARGED (`suppOutsideCount_eq`,
  `sum_card_inter_powersetCard` double count
  `∑_I |supp∩I| = |supp|·C(n-1,k-1)`,
  `card_bad_support_le` Markov in product form — with the
  necessary guard `m0 ≤ |suppAll g|`, without which the
  Nat-truncated factor `(s-m0+1)` makes the statement
  FALSE, counterexample `s<m0`, inter `=0`).
- Union bound DISCHARGED under packaged hypothesis
  (`exists_partition_support_ge`,
  `exists_J_hsupp_of_packaged`): `(2h)·n·C(n-1,k-1) <
  C(n,k)` gives a good J (singleton {I} form proved; the
  full good family is nonempty by the same argument).
  Via `k·C(n,k) = n·C(n-1,k-1)` the packaged condition is
  `2h·k < n`: at paper parameters (`h ~ n^{2.5-ε}`,
  `k ~ n^{ε/10}`) this FAILS — Markov/union is
  insufficient there. Exact gap: need hypergeometric
  tail bound (outside support is hypergeometric, mean
  `s(1-k/n)`; deviation below `m0 ~ n/2` from mean
  `~ s` is a large-deviation event, not Markov-visible)
  or the paper's Thm 4.5 search — NAMED, not extracted.
  Expected outside support per gate `|supp(g)|·(1-k/n)`
  (exact mean from the double count: `s·C(n-1,k-1)/C(n,k)
  = s(n-k)/n`) — recorded; conc. tail not proved here.

## STAGE 2: SQUARED-GROWTH ABSTRACT (relations exact; entailment REFUTED)

Commit a2030a54.
- `MintHypD` alone does NOT entail squared-growth:
  `not_tendsto_sq_partK_le_sample` DISCHARGED (`partK n = n
  ≤ n`, other sequences constant ⇒ squared seq `n²`).
  MintHypD's only sequence relation is `partK_le`.
- Missing relations, exactly (`sq_tendsto_zero_of_relations`
  DISCHARGED): eventual numerator `≤ C1·n^a`, denominator
  `≥ c·n^b`, `a < b` ⇒ squared seq `→ 0` (squeeze).
- Paper sequences satisfy them DISCHARGED
  (`paper_num_bound`: `a = 5-2ε+ε/5`, `C1 = 4W0²`;
  `paper_den_bound`: `b = 5-ε`, `c = 1/2`), from the
  sequence definitions only.
- Hence `tendsto_errBadFiber_of_mintHypD_paper` DISCHARGED
  under sequence-identification hypotheses
  (`Hd.sizeBound = sizeBoundSeq ε` etc.) — those
  identifications are precisely the relations MintHypD
  omits; no other MintHypD field is used.

## STAGE 3: LEMMA53 COLLECTIVE MECHANISM (procedure + shape DISCHARGED; Thm 5.2 input NAMED)

Commit 97e7ac22.
- Procedure formalized: `collectiveEstimate` (spec
  enumeration, exact per-column estimates over good specs,
  denominator `2^{n-|I|}`). Correctness DISCHARGED
  (`collectiveEstimate_eq`: equals avg of
  `columnAcceptProb` over good specs) and accuracy
  DISCHARGED conditional (`collectiveEstimate_accurate`
  via banked `avgEstimate_accurate`, per-column error 0,
  under its named hident/hcard/hbad).
- Cost with choices: `collectiveTotalCost R C I =
  R·collectiveOpCount C I`, `R` = Thm 5.2 choice count
  (fragment loop_research_tcb_01: `r ~ [2^{n^{ε/100}}]`,
  polys `Pr,a` degree `n^{1-ε/6}`).
  `collectiveTotalCost_le` DISCHARGED: `R ≤ 2^u`,
  monomial bound `≤ 2^s`, `s ≤ |I|-t`, `u+t' ≤ t` ⇒
  total `≤ 2^{n-t'}`.
- Collision computation: paper fit `u ~ n^{ε/100}`,
  `t ~ |I|-s ~ n^{ε/10}`, `t' = n^{ε/100}`:
  `u+t' ~ 2n^{ε/100} ≤ n^{ε/10}` eventually since
  `ε/10 > ε/100` — NO collision; saving
  `2^{n-n^{ε/100}}` shape survives choice enumeration.
  Exact criterion DISCHARGED
  (`no_saving_of_choice_exponent_ge`): collision iff
  `u ≥ t` (then bound `≥ 2^n`, no saving concluded).
- Remaining named residue (verbatim content of
  `lemma53_saving` after this stage): (i) a Thm 5.2-style
  family of degree-`n^{1-ε/6}` polys with
  `R ≤ 2^{n^{ε/100}}` choices realizing `1hotSUM` on good
  columns — our exact indicator polys (`R`-analog
  exponential in `h`) do not give this; (ii) fiber counts
  during spec enumeration at `collectiveOpCount` cost
  (procedural justification of the no-`+2^n`-pass cost
  model).

## REMAINING NAMED FIELDS (verbatim)

- `hsupp` at paper parameters via J: support-size route
  needs `|suppAll g| ≥ m0+k` for all gates (not a paper
  fragment); Markov/union route fails (`2h·k < n` false);
  hypergeometric tail / Thm 4.5 search not extracted.
- Squared-growth at abstract MintHypD sequences: relations
  are exactly the eventual `a<b` growth bounds /
  sequence identifications (discharged at paper seqs;
  non-entailment from `partK_le` proved).
- `MintHypD.sens_bound` (trivial exponent only),
  `MintHypD.errBad_tendsto` (defunct averaging form).
- `FastEstimateHyp.lemma53_saving` residue: Thm 5.2
  choice-family existence/count + fiber-enumeration
  procedural cost (above); saving shape itself discharged.

## DOPPLER FIELDS

- N_before (mint_09 after): 2 (hsupp-on-J + squared-growth
  abstract + lemma53 residues, grouped as 2 terms).
- N_after: 2, sharpened: (a) hsupp|J discharged in two
  routes with exact failing condition at paper params
  (`2h·k<n`); (b) squared-growth reduced to named
  relations (discharged at paper seqs, refuted from
  MintHypD alone); (c) lemma53 reduced to Thm 5.2
  choice-family + procedural fiber cost, collision
  criterion exact (`u ≥ t`), paper fit shown
  (`ε/100 ≪ ε/10`).
- net shift: 2 to 2 (residues exact and smaller; no term
  closed unconditionally at paper parameters).
- depth: text depth 1 (no new extraction; Thm 5.2 fragment
  quoted from loop_research_tcb_01 as recorded there).
- error_named: hypergeometric tail not formalized;
  exponents parameterized (`ε` symbolic, rpow sequences);
  choice count `R ≤ 2^{n^{ε/100}}` is a hypothesis form,
  not derived from a constructed Thm 5.2 family;
  `collectiveOpCount` remains a cost-model definition.

## COMMITS

- 561646f4 hsupp discharge routes (EXIT=0).
- a2030a54 squared-growth abstract relations (EXIT=0).
- 97e7ac22 collective procedure + lemma53 shape (EXIT=0).
- This record commit. Explicit pathspecs only; sister WIP
  and mint_02 autostashes untouched.
