# Loop frontierb3b_mint_16: MintHypF3 threshold split, runtime_rel2, a(z,r) joint fraction

DECIDES: (1) threshold-split membership — MintHypF3
with definitional large/small split and total fraction
form; (2) runtime_rel2 composition and MintHypD.runtime
disposition; (3) a(z,r) reconstruction — joint
probabilistic fraction conditional + obstruction.
HOURS: three staged Lean builds via the serialized slot
(S1+S2+S3 verified in one combined build; per-stage
commits are prefixes of it — disclosed), this record,
pathspec commits.
PRIOR CASE: mint_15 (07e38ca6): small-gate averaging
threshold `n^{1/2+2ε/5}`, incremental spec-halving cost,
covering obstruction.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim.

HEAD at room start: 07e38ca6 (mint_15 tip), checked via
git log. Builds via wrapper (owner frontierb3b-mint),
EXIT=0 per stage, standard trio, 0 sorryAx.

## STAGE 1: THRESHOLD-SPLIT MEMBERSHIP (DISCHARGED definitional; tendsto conditional)

Commit 7a48ef6e.
- Split is definitional (`LargeSupport ε g` vs small:
  trichotomy on `suppAll.card`), no membership
  hypothesis needed for cases.
- `eventually_hpackHyper_large` DISCHARGED: packaged
  hypergeometric condition for large gates only,
  eventually, from size gate alone (margin for large
  gates is definitional, mint_13 proof re-quantified).
- `MintHypF3` + `capp12_gated_of_mintHypF3` DISCHARGED
  conditional: eventual two-type split fraction for
  ALL gated circuits (no GateMarginOK hypothesis):
  large via singleton-`𝒥` hyper_large + mint_14 split
  theorem, small via fiber no-√ term; plus accuracy,
  fiber tendsto, collective cost, saving, runtime_rel2.
- Tendsto verdict (exact): total fraction tendsto
  requires small term `(k·W0/(B+1))·#small → 0`, i.e.
  `#small = o((B+1)/(k·W0))`; at paper parameters with
  `#small ≤ 2h ~ n^{2.5-ε}` this fails (exponent
  `1/2-2ε/5` as mint_15). MintHypF3 bad_bound form is
  the two-term bound; its tendsto is the named
  `#small` growth condition — membership gap now
  exactly: gates above margin threshold are handled,
  gates below contribute the named small term.

## STAGE 2: RUNTIME_REL2 (DISCHARGED composition; MintHypD.runtime defunct-drop)

Commit a6353a0a.
- `greedy_total_runtime_rel2` DISCHARGED: mint_13
  greedy correctness (`∃I` good, potential `≤`
  initial) ∧ mint_15 spec-halving total
  `∑ fiberUpdateCost ≤ (2h)·n·2^{n+1}`.
- `MintHypF3.runtime_rel2` field is exactly this
  bound shape on `Hd.runtime`.
- Disposition (checked in-file): `MintHypD.runtime`
  is a bare data field with no relation to `part` in
  MintHypD/MintHypF/MintHypF2 — DEFUNCT as a runtime
  statement (carried only because MintHypD is banked),
  superseded at F3 level by `runtime_rel2`. Per-step
  final-spec bound (`runtime_rel`, mint_14) remains a
  separate named hypothesis; runtime_rel2 uses the
  spec-halving accounting discharged in mint_15.

## STAGE 3: a(z,r) JOINT FRACTION (conditional DISCHARGED; obstruction exact)

Commit 7a55e236.
- Fragment parsed (loop_research_tcb_01 Thm 5.2 full
  quote): `P_{r,a}` polys degree `n^{1-ε/6}`,
  `a(z,r)` choice per `(z,r)`, probability over
  `r ∼ [2^{n^{ε/100}}]` and `x ∼ Column_z(I)` jointly,
  `≥ 1-2^{-n^{ε/500}}` on good columns.
- In-file reconstruction: `r ∈ range (2^B)` patterns,
  `a(z,r)` constant index (degenerate choice),
  `P_{r,a} = choiceFamily3Poly` (mint_13, degree
  `≤ B` general gates), correctness = live-covers
  (mint_14).
- Joint count DISCHARGED (`choiceFamily3_joint_card_eq_sum`).
- Joint fraction DISCHARGED conditional on mint_14
  `hcount`/`hcodes` (uniform over column) + support
  bound: `≥ 1 - Smax/2`
  (`choiceFamily3_joint_correct_fraction`).
- Obstruction DISCHARGED
  (`choiceFamily3_joint_count_le_of_code_ge`): some
  support code `≥ B` in column ⇒ joint good
  `≤ 2^B·(|Column|-1)`. Fields fail at paper
  parameters (codes `[0,4h)`, `B ~ n^{ε/100}`);
  z-dependent `a` cannot avoid covering obstruction
  for restriction families (per-`x` good set empty
  once a code `≥B` appears). Paper's constructed
  family remains named residue.

## REMAINING NAMED FIELDS (verbatim)

- `#small` growth condition for total tendsto
  (`#small = o((B+1)/(k·W0))`; fails at paper
  parameters if all gates small) — MintHypF3 small term.
- `MintHypF2.runtime_rel` per-step final-spec bound
  (completions updates unmodelled); `MintHypD.runtime`
  defunct-drop (superseded by runtime_rel2 at F3).
- Thm 5.2 probabilistic correctness for a constructed
  (non-restriction) family on general gates
  (`hcount/hcodes` fail at paper parameters).
- `MintHypD.sens_bound` (trivial exponent; inside
  `bad_bound` only), `MintHypD.errBad_tendsto`
  (defunct, dropped).
- Squared-growth beyond paper-sequence identifications.

## DOPPLER FIELDS

- N_before (mint_15 after): 2 (membership + runtime/
  Thm5.2 residues).
- N_after: 2, sharpened: (a) membership split now
  definitional with no hypothesis — total fraction
  discharged in two-term form, tendsto isolated to
  `#small` growth (fails paper params as computed);
  (b) runtime_rel2 discharged composition, bare
  MintHypD.runtime dispositioned defunct-drop;
  (c) joint probabilistic fraction conditional +
  obstruction theorem — restriction-family route
  closed negatively at paper parameters.
- net shift: 2 to 2 (residues exact; no unconditional
  closure at paper parameters).
- depth: text depth 1 (Thm 5.2 fragment quoted from
  loop_research_tcb_01 as recorded there).
- error_named: two-term tendsto fails via small term
  (computed exponent, not merely unproved); constant
  `a(z,r)` is degenerate choice (z-dependence cannot
  fix covering obstruction for restrictions, proved);
  cost model definitional.

## COMMITS

- 7a48ef6e MintHypF3 threshold split (EXIT=0).
- a6353a0a runtime_rel2 composition (EXIT=0).
- 7a55e236 a(z,r) joint fraction (EXIT=0).
- This record commit. Explicit pathspecs only; sister
  WIP untouched.
