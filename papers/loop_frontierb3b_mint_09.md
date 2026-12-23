# Loop frontierb3b_mint_09: hsupp refutation + joint existence, squared-growth at paper sequences, collective op-count

DECIDES: (1) the support lower bound `hsupp` — false as
universally quantified, weakest sufficient joint form;
(2) squared-growth hypothesis at explicit paper sequences;
(3) collective summation cost model and the exact
`lemma53_saving` obstruction term.
HOURS: three staged Lean builds via the serialized slot,
this record, pathspec commits.
PRIOR CASE: mint_08 (286afdf7): fiber errBad conditional
discharge under `hsupp`; monomial count on `BoundedWidth`;
symbolic `+2^n` failing term.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim.

HEAD at room start: 286afdf7 (mint_08 tip), checked via git
log. Builds via wrapper (owner frontierb3b-mint), EXIT=0 per
stage, standard trio, 0 sorryAx. (One splice accident this
loop corrupted the working copy against mint_08's fraction
theorem; file restored from HEAD and mint_08 re-verified
EXIT=0 before proceeding — recorded here for audit trail.)

## STAGE 1: HSUPP REFUTATION + JOINT EXISTENCE (DISCHARGED)

Commits dac18fdf (Stage 1+2 combined at the time; see below).
- `suppOutsideCount_eq_zero_of_mem` DISCHARGED: `hsupp` as
  stated in mint_08 (∀ averaged partitions I', outside
  support ≥ m0 for every gate) is FALSE — coordinate gate at
  `a ∈ I'` has outside support `0`.
- Weakest sufficient form (DISCHARGED):
  `exists_good_partition_fiber_supp`: averaging restricted
  to a support-restricted subfamily `𝒥 ⊆ powersetCard k`
  (any nonempty `𝒥`): some `I ∈ 𝒥` with bad-spec count
  bounded by the fiber average over `𝒥`.
  `badSpecs_fraction_le_errBadFiber_supp`: fraction
  `≤ errBadFiber` conditional on `hsupp` restricted to `𝒥`
  (`∀I'∈𝒥`, support `≥ m0`) — `|𝒥|` cancels, no density
  hypothesis needed for the fraction bound.

## STAGE 2: SQUARED-GROWTH AT PAPER SEQUENCES (DISCHARGED)

Commit cbd833d5. Explicit sequences `partKSeq ε n =
⌊n^{ε/10}⌋₊`, `sizeBoundSeq ε n = ⌈n^{5/2-ε}⌉₊`,
`boundBSeq ε n = ⌊n^{2-ε/2}⌋₊`, `suppMinSeq n = ⌊n/2⌋₊`.
`sq_seq_tendsto_zero_paper` DISCHARGED: squared sequence
`≤ 8·W0²·n^{-4ε/5}` eventually (ceil/floor rpow bounds,
squeeze via `tendsto_of_tendsto_of_tendsto_of_le_of_le'`),
hence `→ 0` for `0 < ε < 1`; numerator exponent
`2·(5/2-ε+ε/10) = 5-2ε+ε/5`, denominator exponent
`2·(2-ε/2)+1 = 5-ε`, ratio `-4ε/5`.
`tendsto_errBadFiber_paper` DISCHARGED via mint_08
`tendsto_errBadFiber_of_sq` at these sequences.
Missing MintHypD relations named exactly: the sequence
definitions themselves (MintHypD fields are abstract
functions; growth relations among them are precisely the
paper-parameter sequence identities above).

## STAGE 3: COLLECTIVE OP-COUNT + COMPOSITION (DISCHARGED CONDITIONAL)

Commit (Stage 3): `collectiveOpCount C I :=
2^{n-|I|} · (total monomials)` (no full-assignment pass).
`collectiveOpCount_le_of_boundedWidth` DISCHARGED
(`≤ 2^{n-|I|}·3(2b+1)2^{4b}` on `BoundedWidth b`, monomial
count banked mint_08). `collectiveOpCount_saving_shape`
DISCHARGED conditional: monomial bound `≤ 2^s` with
`s ≤ |I| - t` gives total `≤ 2^{n-t}`.
`capp12_gated_of_eoOf_mint09` composed: gated accuracy +
fiber fraction (`≤ errBadFiber`, tendsto at paper sequences
Stage 2) + subclass op-count + saving shape.
Exact remaining obstruction for pure `lemma53_saving`:
the collective cost model is a definition — justifying it
as fiber counts computed during spec enumeration at the
stated cost, and the collective summation over Thm 5.2
choices `a(z,r)`, remains the named mechanism (verbatim
field `lemma53_saving`).

## REMAINING NAMED FIELDS (verbatim)

- `hsupp` restricted to `𝒥` (support lower bound on the
  averaged subfamily; universal form refuted Stage 1).
- Squared-growth at abstract MintHypD sequences (discharged
  at paper sequences Stage 2; abstract form is the named
  hypothesis of `tendsto_errBadFiber_of_sq`).
- `MintHypD.sens_bound` (trivial exponent only),
  `MintHypD.errBad_tendsto` (averaging form, refuted mint_05).
- `FastEstimateHyp.lemma53_saving` (collective mechanism +
  `+2^n` pass justification).
- EO uniform form (gate-dependent form discharged mint_07).

## DOPPLER FIELDS

- N_before (mint_08 after): 2 (O(1)-degree clause; faithful
  bad_bound + exponent_saving residues).
- N_after: 2, sharpened: (a) transform clause discharged on
  `BoundedWidth` (mint_06); (b) bad_bound discharged in
  fiber form conditional on `hsupp`-on-`𝒥` (universal form
  refuted, joint existence proved), `errBad` tendsto
  discharged at paper sequences, `lemma53_saving` reduced
  to the collective-cost justification.
- net shift: 2 to 2 (residues exact; `hsupp` converted from
  named field to refuted-universal + discharged-joint).
- depth: text depth 1 (no new extraction).
- error_named: `𝒥` density not needed for fraction but
  needed for growth-rate reading of `errBad_tendsto` at
  abstract sequences (paper sequences discharged Stage 2);
  exponents parameterized only (`ε` symbolic, rpow
  sequences); collective cost model is a definition whose
  procedural justification is the named `lemma53_saving`.

## COMMITS

- dac18fdf hsupp refutation + joint fiber existence + fraction (EXIT=0).
- cbd833d5 squared-growth at paper sequences (EXIT=0).
- Stage 3 commit (collective op-count + composition, EXIT=0).
- This record commit. Explicit pathspecs only; sister WIP
  and mint_02 autostashes untouched.
