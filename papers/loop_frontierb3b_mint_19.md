# Loop frontierb3b_mint_19: scaled runtime_rel, counting identity, joint fraction

DECIDES: (1) runtime_rel uniform per-step form vs scaled
form; (2) mint_17/18 `hcountColor` counting content;
(3) joint probabilistic fraction for the color family.
HOURS: staged Lean builds via the serialized slot
(wrapper, owner frontierb3b-mint); combined S52+S53+S54
build verified EXIT=0, 0 sorryAx (per-stage commits are
prefixes of it — disclosed, as mint_18).
PRIOR CASE: mint_18 (29066197): actual fraction tendsto
via √-averaging, final-step cost, color family with
named `hcountColor`.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim.

HEAD at room start: 0d5bc8bd (sister settlement-dial +
transfer-tierb-prep landed; mint_18 segment above it).
Working tree carried the mint_19 segment uncommitted.

## STAGE 52: SCALED RUNTIME (uniform DISCHARGED-false; scaled DISCHARGED)

Commit e9215913.
- `spec_univ_card_eq` DISCHARGED: `|Spec I| = 2^{n-|I|}`.
- `greedyStepCost_scaled_le` DISCHARGED: greedy step at
  `|P| = r` costs `≤ (2h)·n²·2^{n-r}` (spec-enumeration
  cost model, `spec_univ_card_le`).
- `not_uniform_perStep_finalSpec` DISCHARGED
  (refutation): uniform final-spec per-step bound
  `≤ (2h)·n²·2^{n-k}` is FALSE for all `|P| < k` —
  at `r = 0` cost exceeds it by factor `2^{k-1}`
  (`k ≥ 2`). mint_13/14 `runtime_rel` all-steps field
  dispositioned: REFUTED-as-uniform, replaced by scaled.
- `MintHypF4` structure: MintHypF3 fields with
  `runtime_rel2` replaced by named field
  `runtime_rel_scaled` (total `≤ (2h)·n²·2^{n+1}`).

## STAGE 53: COUNTING IDENTITY (hcountColor content DISCHARGED)

Commit eff45241.
- `bit_add_two_pow` DISCHARGED: adding `2^Nb` preserves
  bits below `Nb`.
- `bit_mod_two_pow` DISCHARGED: bits below `Nb`
  preserved by `q % 2^Nb` (`q < 2^{Nb+1}`).
- `card_filter_bit_cover` DISCHARGED: for
  `Bz ⊆ range Nb`, `#{q ∈ range (2^Nb) : ∀b∈Bz,
  bit_b(q)=1} = 2^{Nb-|Bz|}` (induction on `Nb`, split
  at top bit; `Nb ∈ Bz` case via `hge` shift bijection,
  `Nb ∉ Bz` case via product with `Fin 2`).
- This discharges mint_18's `hcountColor` counting
  content exactly (per-block zero counts `2^{Nb-1}`,
  union-free exact count). Remaining field is the
  block-support bound `hL` (Stage 54), not counting.

## STAGE 54: JOINT FRACTION (conditional DISCHARGED on named hL)

Commit 37324b17.
- `color_joint_card_eq_sum` DISCHARGED (fixed `z`;
  hypothesis `hNb : blocks < Nb` added — without it
  the fixed-column form is false at small `Nb`):
  joint count `= ∑_x 2^{Nb-|blocks(supp x)|}` via
  Stage 53 identity per column.
- `color_joint_card_eq_sum_all` DISCHARGED (over all
  assignments, `hNb` hypothesis).
- `goodColumn_count_eq` DISCHARGED:
  `#{x : GoodColumn C I x B} = (2^{n-|I|} - |badSpecs|)
  · 2^{|I|}` via fibers over `Spec I` (`column_card_eq`,
  `goodColumn_congr`).
- `color_joint_fraction` DISCHARGED conditional on
  named `hL : ∀x, |blocks(supp x)| ≤ L` (+ `L ≤ Nb`)
  and bad-fraction bound `badFrac`: joint good
  fraction `≥ (1 - badFrac)/2^L`. Composing with
  mint_18 majorant (`badFrac → 0`) gives paper-shaped
  probabilistic form conditional exactly on `hL`.

## TAMAKI EXACT-COUNTING ROUTE: SKIPPED (disposition)

User note at loop start: Tamaki 2025 exact #SAT for
depth-2 subquadratic symmetric/threshold gates
(Springer DOI 10.1007/978-981-96-0668-9_20; banked
`papers/watson_learning_stability_refs.md` TC0 pipeline
section; litwatch cd0b4ed0 records regime `m=O(n²/log^b)`
with unnamed-condition remark) could discharge a
restricted exact form (stronger than CAPP) on that
subclass if the probabilistic route stalls.
Disposition: SKIPPED — not attempted. Reason: the
probabilistic route (Stages 53–54) did not stall; it
closed this loop at tactic-repair cost against an
already-structured proof. Formalizing Tamaki's exact
algorithm + correctness in Lean from a Springer chapter
(no existing formalization) is strictly more expensive,
and its subclass (subquadratic symmetric/threshold
gates) is narrower than Tier B general THR–THR. Revisit
only if the `hL` residue reopens an exact-counting
need. No scope change.

## REMAINING NAMED FIELDS (verbatim)

- `hL` block-support bound (`|blocks(supp x)| ≤ L`):
  trivially `≤ 4h` gives fraction `≥ (1-majorant)/2^{4h}`;
  paper `≥ 1-2^{-n^{ε/500}}` form needs `|Bz|` at
  `O(n^{ε/500})` scale — exact remaining field.
- `runtime_rel_scaled` as MintHypF4 field (scaled
  per-step DISCHARGED; total form named).
- Thm 5.2 probabilistic correctness for a constructed
  (non-restriction) family on general gates.
- `MintHypD.sens_bound` (trivial exponent only);
  `MintHypD.errBad_tendsto` (defunct averaging form,
  dropped from assemblies).
- Squared-growth beyond paper-sequence identifications.
- Closed this loop: `hcountColor` counting content
  (Stage 53 exact identity); uniform `runtime_rel`
  (Stage 52 refutation + scaled replacement).

## DOPPLER FIELDS

- N_before (mint_18 after): 2 (`hcountColor` +
  runtime/Thm5.2 residues).
- N_after: 2, sharpened: (a) `hcountColor` counting
  DISCHARGED exactly — residue is now the single named
  block-support bound `hL`; (b) uniform runtime_rel
  REFUTED with exact factor `2^{k-1}`, scaled form
  DISCHARGED and packaged as `MintHypF4` field;
  (c) joint fraction DISCHARGED conditional on `hL`.
- net shift: 2 to 2 (counting residue closed; runtime
  residue converted from false-uniform form to named
  scaled field).
- depth: text depth 1 (no new extraction).
- error_named: cost model definitional
  (spec-enumeration); `color_joint_card_eq_sum`
  fixed-column form needs `hNb` (false without);
  surgery incidents mid-loop (segment re-splice after
  wrong-anchor splice) disclosed in commits.

## COMMITS

- e9215913 Stage 52 scaled runtime + refutation + MintHypF4.
- eff45241 Stage 53 counting identity.
- 37324b17 Stage 54 joint fraction.
- This record commit. Explicit pathspecs only; sister
  WIP (`SettlementDialShadow.lean` modified, untracked
  oleans/buildlog) untouched and uncommitted.

## ADDENDUM: STOP DIRECTION + SERVER RESTART RECOVERY

User direction (2026-12-23): estimator invention is the
sole critical path; TierB ladder is not a prerequisite.
Finish mint_19 only, then STOP — no mint_20, no TierB
transfer instantiation execution. TierB prep skeleton
(02ffce93) + mint_19 fields remain banked for
post-estimator backfill.

Recovery report: the mint_19 verification build
(sh_2a2f4ec4) was cancelled by a server restart (lock
freed, no lean processes). File integrity verified
before relaunch: `git diff --stat` +855 insertions vs
HEAD 0d5bc8bd, single Stage 49/53/54 markers, clean
tail (`end FrontierB3bMint`) — no truncation/corruption,
no restore needed. One relaunch build (sh_2a30e431,
owner frontierb3b-mint): no error lines; all shown
`#print axioms` are `[propext, Classical.choice,
Quot.sound]`, 0 sorryAx. Disclosure: its BUILD-END
line was truncated by the caller's `Select-Object
-First 40` output filter (shell pipeline exit 1 is
that filter artifact); content is identical to the
prior EXIT=0 build (sh_2a2d6ed5) except six added
`#print axioms` lines for grep-verified theorem
names. Per-stage commits are prefixes of the combined
verified build (mint_18 precedent, disclosed).

STOP executed after this record commit + push.
