# WATSON loop phicasepair_01 - clock-free Phi pair case (kernel): PhiStep pair term is sum-shaped (no correction), pair soundness closes by IH + additivity over the three Phi forms; straight/cf4/depth-1 unconditional instances. Pair case ONLY; simultaneous hitting unchanged (sqbound's search problem).

QUESTION: Prove the clock-free Phi pair case in `lean/PhiCasePair.lean`
(import `SlotIIAtom` only, definitions replayed from the read-only
`lean/ClockFreePhiShadow.lean` with attribution): for arbitrary
subcodes `cf cg`, empty-oracle queries of `.pair cf cg` are bounded
by `Phi (F+1) (.pair cf cg) x` in terms of the component IH forms
(PhiRec-step, PhiPsi, Bnd), plus the `tmCost` form. The hard
rfind'/prec subcodes inside components are handled by the IH
(structural induction on the code), NOT by simultaneous hitting.

CENSUS:
- Banked PhiStep pair term (`ClockFreePhiShadow` line 2569):
  `PhiStep prev F (.pair cf cg) x = PhiStep prev F cf x +
  PhiStep prev F cg x` — SUM-shaped, not max. PhiAuxStep pair term
  (line 1178) likewise. No redefinition needed; no correction to
  integrate. `PhiRec (F+1) (.pair cf cg) x` therefore splits as a sum.
- `OEvalnQ` pair clause (`SlotIIAtom` lines 523-527): at fuel `F+1`,
  guard `x ≤ F`, subevals at the same fuel `F+1`,
  return `(Nat.pair yf yg, qf + qg)`. Query additivity is definitional.
- The other two Phi forms over a pair are closed-form max-rank
  bounds: `Bnd (.pair cf cg) F` (codeSize `1+sf+sg`, ranks `max`) and
  `PhiPsi F (.pair cf cg) x` (erank pair `= max (rank cf) (rank cg)`,
  `fFac = 1`). Both dominate the sum of the component forms:
  Bnd by factor monotonicity in each rank + size `1+sf+sg ≥ sf+sg`;
  PhiPsi by `psiFactor_le_pair` (per-component
  `(sqrt F+3)^(erank c) * fFac F c x ≤ (sqrt F+3)^(erank (.pair c cg))`
  for `x ≤ F`: leaves/pair/comp via `fFac = 1` and erank ≤ rank;
  prec/rfind' via `fFac ≤ sqrt F + 3` and `erank + 1 = rank ≤ erank pair`).
- hd/sqbound simultaneous-hitting is a different problem (existence
  of a common zero of two components under one rfind' search); here
  Phi is a bound definition and the pair case is pure additivity.
  No simultaneous-zero claim is made or needed.

RESULTS (all kernel, `lake env lean lean/PhiCasePair.lean` EXIT=0,
0 `sorryAx`, axioms printed for the four main theorems):
- `PhiStep_pair_sound`: step-level induction step, any `prev`:
  component PhiStep bounds at fuel `F+1` give
  `q ≤ PhiStep prev F (.pair cf cg) x`.
- `Phi_pair_sound` (MAIN): for all `F cf cg x y q`, from the six
  component IH hypotheses (PhiRec-step, PhiPsi, Bnd for each of
  `cf`, `cg`, at the actual subeval outputs),
  `OEvalnQ (fun _ => false) (F+1) (.pair cf cg) x = some (y,q)`
  implies `q ≤ Phi (F+1) (.pair cf cg) x`. Proof: `pair_eval_split`
  (adapted from the banked PhiRec pair case) + sum lemmas
  `Bnd_add_pair_le`, `PhiPsi_add_pair_le` + `PhiStep_pair_term`.
- `Phi_pair_sound_tmCost`: same hypotheses,
  `tmCost (fun _ => false) (F+1) (.pair cf cg) x = (F+1, q)` implies
  `q ≤ Phi (F+1) (.pair cf cg) x` (failure case `q = 0` by the
  tmCost none-branch).
- `Phi_pair_sound_straight` (unconditional for straight components):
  via new straight soundness `straight_eval_le_PhiStep`
  (induction on the code; comp at `out0Val` via `evalB_eq_OEvalnQ`),
  `PhiStep_straight_le` (adapted from banked), and
  `codeSize ≤ PhiPsi`/`codeSize ≤ Bnd` for straight codes.
- Sanity instances: `cf4` (sqbound line 2617, replayed; straight by
  `rfl`) paired with `.query`: `cf4_query_pair_sound`, and
  `PhiRec (F+1) (.pair cf4 .query) x = 1` (`rfl`); depth-1
  `.pair .query .query`: `depth1_pair_sound`,
  `PhiRec (F+1) (.pair .query .query) x = 2` (`rfl`).

VERDICT PER CASE:
- `.pair cf cg`, PhiRec form: CLOSED by IH + sum term (banked term
  already sum-shaped; no correction).
- `.pair cf cg`, PhiPsi/Bnd forms: CLOSED by the sum lemmas above
  (component domination + size slack `1+sf+sg`).
- `.pair cf cg`, min-form Phi + tmCost: CLOSED (`Phi_pair_sound`,
  `Phi_pair_sound_tmCost`).
- Straight components (incl. cf4, depth-1): CLOSED unconditionally.
- prec/rfind'/comp cases: NOT in scope here; they enter only as IH
  hypotheses for arbitrary subcodes. Simultaneous hitting for
  rfind' over a pair: unchanged, sqbound's search problem.
- No claim beyond the pair case.

TETHER lines (triangulation, sqbound_01-16 / tm2slot_01 form):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  (the banked PhiRec machinery already returns the component bounds;
  the pair step improves it by one constructor, nothing rebuilt)
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
  (the pair term was already in the closure as a sum; the work was
  finding that the min-form also closes over a pair, not a new atom)
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else."
  (the sought shape `q ≤ Phi (F+1) (.pair cf cg) x` written as an
  ordinary term over the three banked forms, bound by the IH forms)
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-16. TRIANGULATED.

BUILD: standalone `lake env lean lean/PhiCasePair.lean`, EXIT=0,
0 sorryAx (axioms printed at file end). Serialized build only
(checked no lean/lake process before building).
