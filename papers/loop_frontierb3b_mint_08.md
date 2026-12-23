# Loop frontierb3b_mint_08: fiber errBad tendsto + subclass lemma53 shape + MintHypE composition

DECIDES: (1) `errBad_tendsto` via the fiber route (exact
fraction bound + limit at paper parameters, or exact
diverging term); (2) `lemma53_saving` restricted form on
the `BoundedWidth` subclass (monomial-count computation);
(3) composed `MintHypE`-style assembly with remaining named
fields verbatim.
HOURS: three staged Lean builds via the serialized slot,
this record, pathspec commits.
PRIOR CASE: mint_07 (7f85ab41): EO discharged on
`BoundedWeight` (gate-dependent form); weighted gate does
not force `Wmax=O(1)`; `errBad_tendsto` refuted at trivial
sensitivity (averaging form).
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim. Conditional results
name their fields verbatim.

HEAD at room start: 7f85ab41 (mint_07 tip), checked via git
log. Builds via wrapper (owner frontierb3b-mint), EXIT=0 per
stage, standard trio, 0 sorryAx (prints added in final
commit, re-verified EXIT=0).

## STAGE 1: CENTRAL BINOMIAL SQUARED BOUND + FIBER SQUARES (DISCHARGED)

Commit 890c8859. `centralBinom_sq_mul_le`:
`(centralBinom r)²·(3r+1) ≤ 4^{2r}` by induction via
`Nat.succ_mul_centralBinom_succ` (step inequality
`(2r+1)²(3r+4) ≤ 4(r+1)²(3r+1)`, `ring_nf`+`omega`).
`choose_odd_le_two_mul_central`, `choose_sq_mul_succ_le`:
`(C(m',⌊m'/2⌋))²·(m'+1) ≤ 4^{m'}` for all `m'` (even via the
induction with `(2r+1) ≤ (3r+1)`; odd `m'=2r+1` via
`C(2r+1,r) ≤ 2·C(2r,r)`, `r=0` by `decide`-simp).
`supp_add_zeros_card`, `fiberAbs_sq_mul_le`: fiber squared
bound `(fiber)²·(m'+1) ≤ 4^{n-|I|}`.

## STAGE 2: errBad_tendsto VIA FIBER ROUTE — CONDITIONAL DISCHARGE, EXACT GAP TERMS

Commit 266bad90. `errBadFiber sizeBound partK boundB suppMin W0 n
:= (S·k·W0)/((B+1)·√(m0+1))` (casts). DISCHARGED:
- `badSpecs_fraction_le_errBadFiber`: under bounded weights
  + support lower bound `m0 ≤ suppOutsideCount` on every
  averaged partition (named `hsupp`), the chosen partition's
  bad-spec fraction `≤ errBadFiber n` (per-term squared
  fiber bound → real sqrt bound → EO sum → divide).
- `tendsto_errBadFiber_of_sq`: `errBadFiber → 0` from the
  named squared-growth hypothesis
  `(S·k·W0)²/((B+1)²(m0+1)) → 0` (sqrt continuity).
Asymptotics at paper parameters (`S~n^{2.5-ε}`, `k~n^{ε/10}`,
`B~n^{2-ε/2}`, `m0~n`, `W0=O(1)`): squared sequence
`~ n^{5-2ε}·n^{ε/5}/(n^{4-ε}·n) = n^{-2ε/5} → 0` — tendsto
HOLDS on this regime, conditional on `hsupp` (support lower
bound on the averaged partitions; gates with small outside
support are the exact obstruction: with `m0` bounded the
squared sequence is `~n^{1+ε/5}`-divergent, recorded term).
Verdict vs mint_05: `MintHypD.errBad_tendsto` (averaging
`errBadOfAveraging` form) remains REFUTED at trivial
sensitivity; the fiber form `errBadFiber` replaces it and
its tendsto is discharged conditional on the named growth +
`hsupp` fields. MintHypD's own `errBad_tendsto` field status
unchanged (named, false-shaped at averaging form).

## STAGE 3: SUBCLASS LEMMA53 SHAPE + COMPOSITION (DISCHARGED CONDITIONAL)

Commit c0f55e01 (+ prints commit). DISCHARGED:
- `mons_card_le_of_boundedWidth`: monomials per gate
  `≤ (2b+1)·2^{4b}` on `BoundedWidth b` (subsets of the
  `4h≤4b` one-hot variables of size `≤2b`, counted by
  `(2b+1)·2^{4b}` via `Nat.choose` sum bound) — constant in
  `n` for fixed `b`, so `log2 M = O(b) ≪ k=n^{ε/10}` ✓.
- `symbolicOpCount_sub_le_of_boundedWidth`: symbolic cost
  minus the `2^n` full pass `≤ 2^{n-|I|}·3(2b+1)2^{4b}`.
  Exact failing term for a pure `2^{n-n^{ε/100}}` saving:
  the `+2^n` full-assignment pass in `symbolicOpCount`
  (mint_05 definition) — `lemma53_saving` restricted form
  holds for the spec-monomial part; total saving still
  needs the collective mechanism (named).
- `capp12_gated_of_eoOf_mint08`: gated accuracy (MintHypD,
  banked) + fiber fraction `≤ errBadFiber` (Stage 2,
  conditional on `hsupp`) + subclass op-count (monomial
  bound discharged above, no longer a named `hmons`) +
  saving shape (`exponent_saving_of_fast`, banked).

## REMAINING NAMED FIELDS (verbatim)

- `hsupp` support lower bound (`m0 ≤ suppOutsideCount` on
  averaged partitions) — gates with small outside support
  are the exact obstruction term.
- Squared-growth hypothesis of `tendsto_errBadFiber_of_sq`
  (`(S·k·W0)²/((B+1)²(m0+1)) → 0`) — true at paper
  parameters per computation above, named as field.
- `MintHypD.sens_bound` (trivial exponent only),
  `MintHypD.errBad_tendsto` (averaging form, refuted at
  trivial sensitivity — superseded by fiber form).
- `FastEstimateHyp.lemma53_saving` (collective summation
  mechanism; subclass spec-part discharged, `+2^n` term named).
- EO uniform form (gate-dependent form discharged mint_07).

## DOPPLER FIELDS

- N_before (mint_07 after): 2 (O(1)-degree clause; faithful
  bad_bound + exponent_saving residues).
- N_after: 2, sharpened: (a) transform clause discharged on
  `BoundedWidth` (mint_06), predicate identification still
  UNGROUNDED; (b) bad_bound discharged in fiber form with
  tendsto conditional on `hsupp` + squared growth (both
  true at paper parameters per computation; `m0`-small gates
  exact obstruction), `lemma53_saving` reduced to the
  `+2^n` term + collective mechanism.
- net shift: 2 to 2 (residues exact; tendsto converted from
  refuted averaging form to conditional fiber discharge).
- depth: text depth 1 (no new extraction).
- error_named: `hsupp` is a hypothesis on all averaged
  partitions (stronger than Thm 4.5's searched partition);
  central-binomial `√` saving used in squared form only;
  exponents parameterized, not modelled as reals with rpow.

## COMMITS

- 890c8859 central binomial squared bound + fibers (EXIT=0).
- 266bad90 fiber errBad fraction + tendsto (EXIT=0).
- c0f55e01 monomial count + symbolic sub + composition (EXIT=0).
- prints commit (EXIT=0 re-verified).
- This record commit. Explicit pathspecs only; sister WIP
  and mint_02 autostashes untouched.
