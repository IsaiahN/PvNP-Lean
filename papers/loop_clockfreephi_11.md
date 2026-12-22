# Clock-free Phi increment 11: visited-only charging banked, comp comparison settled both directions, min-form rep2 crossing discharged

Decision (dial-or-zoom): ZOOM into the visited-trajectory
stratum (structural term-shape mismatches at prec/comp, not a
constant dial).

Task 1 — visited-only charging (11a, kernel, standard trio):

- `prec_round_exists_le_sqrt`: on a successful prec evaluation
  at fuel F+1 on `pair a m`, every earlier round `j < m`
  succeeds at fuel F and its `out0Val` (the actual cg round
  input component `i_j`) is `≤ sqrt F`. Mechanism: cg guard
  `pair a (pair j i_j) ≤ F` forces `i_j*i_j ≤ F` (via
  `sq_le_pair_right`/`le_pair_right`); earlier rounds by
  induction on m with fuel persistence.
- `PhiStepP_prec_cg_sum_le_double_sum_of_succ` (needs
  `1 ≤ snd x`; at snd = 0 the `j = 0` slot is not a visited
  round): the PhiStepP prec cg sum over visited inputs is
  charged slotwise into the full sqrt-range double sum.
- `PhiStepP_prec_le_PhiAuxStep_prec_of_succ`: conditional
  prec-node comparison with ZERO slack, given step comparisons
  for cf, every cg term, and the prev term on the successful
  trajectory. Consistency with loop_10a counterexamples: the
  surviving direction is PhiStepP ≤ PhiAuxStep at prec nodes
  (CE2 instance values 1 ≤ 8 fit; the reverse direction would
  need slack ≥ 7 already at snd = 0, and CE1's break is at the
  comp min-clamp `Bnd cf`, not at prec). The cf/cg/prev
  hypotheses are the remaining named inputs; no unconditional
  prec comparison is claimed.

Task 2 — comp comparison round 2, settled both directions
(11b, kernel, standard trio):

- Direction B PROVED: `Phi_comp_le_const_mul_PhiCompEnv`:
  `Phi F (.comp cf cg) x ≤ C * PhiCompEnv F cf cg x` with
  explicit `C = codeSize (.comp cf cg) * (sqrt F + 3)^erank
  (.comp cf cg)` (Phi ≤ PhiPsi, fFac at comp = 1, envelope
  positive via `PsiEnv_pos`/`PhiCompEnv_pos`).
- Direction A REFUTED for every constant C:
  `not_PhiCompEnv_le_mul_Phi_succ_succ` (kernel): at straight
  code `.comp .succ .succ`, `Phi = 0` (via
  `PhiRec_comp_succ_succ`: PhiStep succ = 0 at every fuel)
  while `PhiCompEnv > 0`, so `PhiCompEnv ≤ C * Phi` fails for
  all C — ratio unbounded, degenerate at straight code. No
  erank/rank exponent-gap family is needed; the obstruction is
  the min-form's PhiRec = 0 stratum against always-positive
  envelope terms.

Task 3 — substitution transfer (11b):

- Min-form Phi rep2 crossing DISCHARGED:
  `Phi_cross_rep2` (kernel, m ≥ 4): gadgetSq1-form at
  `k = m²+2m+10` and gadgetSq0-form at `k0 = m²+2m+9` are both
  `< Phi (k*k) (precTower 4) (pair m m)`, by
  `lt_min` over the three components: PhiRec via loop_10b's
  `PhiRec_cross_rep2`, PhiPsi via extracted
  `sq_lt_PhiPsi_precTower4`, Bnd via extracted
  `sq_lt_Bnd_precTower4`, gadgets ≤ k*k via
  `gadgetSq1_le_sq_of`/`gadgetSq0_le_sq_of`.
- Therefore the PhiSubst `hPhiRecCrossRep` input shape is now
  discharged at rep2 for BOTH the PhiRec component (loop_10b)
  and min-form Phi itself (this increment); rep1 was already
  unconditional (`sq1_cross`/`sq0_cross`). Other PhiSubst
  conditionals unchanged.
- PhiAssembly transfer NOT claimed, and comparison-based
  transfer at the comp node is impossible in direction A
  (∀C refutation above; CE3 in loop_10a). At precTower 4
  specifically, `PhiAssembly = PhiP` tower vs gadget remains
  unnamed/open; direction B (`Phi ≤ C·PhiCompEnv`) does not
  yield `gadget < PhiAssembly` (wrong direction).

Native disclosure: the five loop_10a counterexample theorems
still carry `Lean.ofReduceBool` (`native_decide`) axioms —
carried unchanged, not subsumed by the conditional prec lemma
(its cf/cg/prev hypotheses are not discharged at the CE
instances). All loop_11 theorems are kernel with standard
trio; final full-file serialized build EXIT=0, 62 axiom
prints, native axioms on exactly the five CE theorems.

No claim beyond comparisons/crossings as stated. Persistence
UNKNOWN full sense; minimum stays 7. No P=NP/P≠NP claim.
