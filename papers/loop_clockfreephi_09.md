# Clock-free Phi increment 09: sharp PhiAssemblySharp (no 3^F), substitution verdicts recomputed

Decision (dial-or-zoom): ZOOM.  The `3^F` factor in
PhiAssemblyBound (loop_08) is structural overestimate: the PhiP
prec prev-fuel term is only taken when snd >= 1 and decreases
snd, so the prev chain unrolls over snd levels, not fuel levels
(sister BothCollapse collapse_25 independently formalized the
joint (fuel,snd) envelope / EBprecG decomposition).  PhiStepP
charges (snd+1) cf copies per level, so the unrolled prec cost
is quadratic in snd — absorbed by one extra `(Env+3)` exponent
level per prec rank, not by `3^F`.

Sharp form (banked, kernel):
`PhiAssemblySharp F c x = codeSize c * (Env F c x + 3)^(rank c + 1)
* (sqrt (Env F c x) + 3)^(rank c + 1) * 3^(rank c)`
with the loop_08 recursive envelope Env = PhiAssemblyEnv
(comp cf-envelope via vBoundU, prec cg visited inputs via
out0Val <= max input (vBoundU ..), rfind' visited inputs via
stopIdx <= sqrt F).  Theorems: PhiP_prec_strengthened_succ
(quadratic coefficients (snd+1)(snd+2) / snd(snd+1), exact
unrolling), PhiP_sharp_induction + PhiP_le_PhiAssemblySharp
(simultaneous fuel induction: general bound + strengthened prec
bound; the (Env+3)^(rank+1) factor absorbs the quadratic snd
factor, no 3^F), PhiAssembly_le_PhiAssemblySharp (code
induction: comp via PsiEnv envelope terms, prec via PhiP bound,
rfind' via stopIdx count into the rank exponent).
Shape note vs BothCollapse Psi-v4/PsiU3m2v2: those are
step-recursive EBT3/EBprec forms (cf once per snd level);
PhiStepP's prec clause charges (snd+1) cf copies per level, so
the sharp form here is quadratic-in-snd per prec node, absorbed
as above — shapes are analogous (size x envelope-base^rank x
3^rank) but not identical terms; no BothCollapse term is
replayed or identified.

Substitution verdicts under Sharp (kernel arithmetic, gadgets
cited not reproved):
- Squared: sharp_precTower4_crossing: gadget
  (k-2)(k-1)/2+1 < PhiAssemblySharp (k*k) (precTower 4) (pair m m)
  for all k >= 1 (bound-form crossing, via
  (k+3)^2 <= Sharp from sqrt Env >= k).  Corollaries at the
  banked sq1 representative k=m*m+m+10, sq0 representative
  k=m*m+m+9 (via k-1 + Sharp fuel monotonicity), and the
  PhiSubst corrected representative k=m*m+2*m+10
  (sharp_sq_crossing_rep2_boundform).  Actuals (cited):
  tmCost at precTower 4 / pair m m at squared fuel is (k*k, 0)
  (banked sq_cross_precTower4), so actual queries 0 decide the
  sq gadgets gap-side; combined bound-form-crossing/actual-zero
  theorems banked.
- Product: sharp_prod_crossing_boundform: altQ d <
  PhiAssemblySharp (3d+4) (rfindNest (3d+3)) 0 for all d >= 1
  (bound-form crossing).  Actuals (cited): queriesEmpty at
  rfindNest <= 1 (banked integrated rfindNest query bound), so
  actuals gap-side vs altQ; combined theorem banked.

PhiSubst conditional transfer: NONE discharged.  The PhiSubst
(ff95841a) inputs (hPhiRecCrossRep at rep k=m*m+2*m+10,
sq_cross_banked_of_input) are about the banked min-form Phi /
PhiRec component crossing the gadgets.  Sharp crossings above
are for PhiAssemblySharp (a different bound); PhiAssembly vs
PhiRec/Phi comparison remains obstructed at prec (cg
out0Val-argument vs PhiAuxStep i<=sqrt F enumeration) and comp
(envelope sum vs min-form) per loop_08, so hPhiRecCrossRep is
neither discharged nor refuted by these lemmas — it stays
exactly as conditional in PhiSubst.  What Sharp does discharge
is the analogous bound-form crossing for the PhiAssembly
target at all three representatives, with actuals gap-side.

Final full-file build: EXIT=0 serialized; printed axioms
standard trio, 0 sorryAx.

No claim beyond assembly/sharpness as stated.  Persistence
UNKNOWN full sense; minimum stays 7.  No filler claim, no
P=NP or P-neq-NP claim.
