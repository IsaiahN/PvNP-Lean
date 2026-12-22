# Clock-free Phi increment 10: comparison obstructions formalized (counterexamples), PhiRec rep2 crossing discharged

Decision (dial-or-zoom): ZOOM at prec/comp terms — the
mismatches are structural, and this increment proves both
domination directions false at the prec/comp nodes on
successful trajectories, then discharges the PhiRec-component
rep2 crossing directly (no comparison needed).

Comparison lemmas status: REFUTED both directions (kernel
counterexamples on concrete successful instances; kernel
`decide` cannot reduce the WF-recursive OEvalnQ/PhiStepP/
PhiAuxStep defs, so the five counterexample theorems use
`native_decide` — `Lean.ofReduceBool` axioms printed on exactly
those five theorems, disclosed here and in the commit; every
other theorem in the file remains standard-trio):

- CE1 (PhiStepP <= PhiAuxStep fails): c = .comp (.prec .query
  .query) (.pair .succ .succ), F = 148, x = 3.  Evaluation at
  fuel 149 succeeds, some (0, 9).  PhiStepP (PhiP 148) = 25
  (prec effort at yg = pair 4 4 = 24 unrolls quadratically over
  snd through the PhiP prev chain), PhiAuxStep (PhiAux 148) =
  17 (comp clause clamps cf effort to
  min (EBSumOfC .. 24) (Bnd cf 149) = Bnd = 15, plus cg term 2).
  The min-clamp is the obstruction: actual cf effort at the
  visited input yg can exceed Bnd cf while the EBSumOfC
  envelope is clamped away.
- CE2 (reverse fails): .prec .query .query at fuel 3, x = 2
  (snd 0): evaluation succeeds some (0, 1); PhiStepP term = 1
  (snd-gated cf-only), PhiAuxStep term = 8 (ungated double sum
  over i <= sqrt F plus PhiAux prev chain).  The ungated
  PhiAuxStep prec clause dominates at snd 0.
- CE3 (comp, C = 1): PhiCompEnv at the CE1 instance (F = 25
  form) is 48 while banked min-form Phi there is <= PhiRec =
  25, so PhiAssembly (.comp cf cg) <= Phi (.comp cf cg) fails
  at C = 1.  General C > 1 and the reverse Phi <= PhiCompEnv
  are obstructed by the rank-vs-erank exponent gap (PhiPsi
  comp exponent is rank-max; PhiCompEnv exponents are
  erank-based with an envelope sqrt factor) — named next
  lemmas, not banked: a formal family refuting uniformly-explicit
  C would need PhiRec/Bnd lower bounds at a rank/erank-gap
  family (e.g. cf = .prec .query (precTower n) shapes).

hPhiRecCrossRep disposition: DISCHARGED for the PhiRec
component.  PhiRec_cross_rep2 (kernel, trio): for m >= 4,
gadgetSq1-form (k-2)(k-1)/2+1 at k = m*m+2*m+10 and
gadgetSq0-form (k-3)(k-2)/2+1 at k0 = m*m+2*m+9 are both
< PhiRec (k*k) (precTower 4) (pair m m), via
PhiRec >= LB 4 m (PhiStep_precTower_ge) and the LB chain
LB2_ge_sq_sub_one / LB3_ge / LB4_gt_rep:
k*k < LB 4 m for all k <= ((m-1)^2+(m-2))^2-1, which covers
both representatives m >= 4.  Scope note: this discharges the
PhiSubst hPhiRecCrossRep INPUT shape (PhiRec crossing at the
corrected representatives pair m m = m^2+2m) for
Phi := PhiRec.  It does not give the min-form Phi crossing at
rep2 (Phi = min of three components; the banked unconditional
min-form crossing is at rep1 m*m+m+10 via sq1_cross), and it
does not transfer to PhiAssembly (CE1/CE3 obstructions).

Assembly sharpness (task 3): bound-form crossings under Sharp
(loop_09: precTower4 sq ∀k, rfindNest product ∀d≥1) vs actuals
gap-side (tmCost (k*k) precTower4 = (k*k, 0) banked;
rfindNest queries <= 1 banked).  The sharpness gap term is the
prec cg out0Val sum: PhiStepP charges cg at the actual visited
inputs pair fst (pair j (out0Val (.prec cf cg) (pair fst j) F)),
whose snd components are <= sqrt F on successful trajectories
(cg guard: pair fst (pair j i_j) <= F forces i_j*i_j <= F —
the prec_rec_le_sqrt mechanism, BothCollapse loop_collapse_04,
not replayed here).  Next lemma stated: on successful prec
trajectories, PhiStepP prec cg-sum <= snd * (sqrt F + 1) *
max-term over i <= sqrt F of PhiStepP cg at
pair fst (pair j i) — i.e. visited-only charging replacing the
quadratic (snd+1)(snd+2) coefficients of loop_09's
strengthened bound.  Not banked this increment.

Final full-file build: EXIT=0 serialized; 46+5 axiom prints,
all standard trio except the five disclosed native_decide
counterexample theorems (Lean.ofReduceBool) and LB4_gt_rep
(propext, Quot.sound only).

No claim beyond comparisons/counterexamples and the PhiRec
rep2 discharge as stated.  Persistence UNKNOWN full sense;
minimum stays 7.  No filler claim, no P=NP or P-neq-NP claim.
