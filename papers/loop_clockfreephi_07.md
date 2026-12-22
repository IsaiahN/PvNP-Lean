# Clock-free Phi increment 07: four case files integrated (pair/comp/prec/rfind), assembly-by-cases blocked at def mismatches

Integration (constructor order, sections appended before the axiom
prints in lean/ClockFreePhiShadow.lean, case files unmodified,
attribution headers in each section; serialized rebuild EXIT=0
after each append, axiom prints standard trio per section):

- PAIR (PhiCasePair, d0862971): INTEGRATED on banked defs verbatim.
  PhiStep_pair_sound (PhiStep prev pair induction step),
  Phi_pair_sound (min-form Phi, three componentwise IH forms per
  component), Phi_pair_sound_tmCost, straight-line instances
  (Phi_pair_sound_straight, cf4/depth-1). The case file's duplicate
  PhiStep_straight_le copy omitted; banked theorem (identical
  statement) reused. Banked PhiStep pair clause (line 2569) already
  sum-shaped, as the case file recorded.
- COMP (PhiCaseComp, fa77c829): INTEGRATED as PhiCompEnv corollary
  section. PsiU2/EBT2/EBT3 replay chain + PsiEnv/PhiCompEnv
  envelope: queries_comp_le_PhiCompEnv / tmCost_comp_le_PhiCompEnv
  (arbitrary cf cg, clock-free), sq-tower straight test, loop_18
  clamp instance (PhiCompEnv 36 >= EBT3 24). Banked Phi (min-form)
  NOT redefined and not decomposed termwise (it cannot be: min of
  three components); banked precChain/stopIdx reused.
- PREC (PhiCasePrec, 45fbb867): INTEGRATED verbatim as the
  PhiStepP/PhiP section. Snd-gated prec clause identical in shape
  to banked PhiStep prec clause; prec_eval_le_PhiP /
  prec_queries_le_PhiP for arbitrary cf cg, PhiP_precChain_zero,
  depth3 guardmax. Def mismatch vs banked: PhiStepP's rfind'
  clause is same-step PhiStepP prev F cf, whereas banked PhiStep
  uses PhiAuxStep (PhiAux F) F cf — PhiP is a distinct variant,
  kept separate (no identification claimed). Banked precChain
  reused (identical copy omitted). The case file's
  `set_option maxHeartbeats 400000 in` on eval_empty_le_PhiP_aux
  is retained verbatim from the standalone file (disclosed; it
  was not introduced or escalated by this integration).
- RFIND (PhiCaseRfind, 94e88af9): INTEGRATED as conditional
  corollaries. PhiRfindTerm/queriesEmpty/PhiQ + triangular tests
  replayed; banked rfindNest/rfindNest_eval_eq/
  stopIdx_rfindNest_zero reused; rfind-file OEvalnQ_persist_le
  renamed OEvalnQ_persist_le_rfind (prec section carries the
  explicit-O form). Main two-fuel IH DISCHARGED at banked Phi
  (rfind_queries_le_PhiRfindTerm_bankedPhi_discharged: for
  Phi := fun c x F => Phi F c x, via persistence +
  eval_empty_le_Phi). Promptform stays conditional: its
  Phi-monotonicity-in-fuel hypothesis is not banked for the
  min-form Phi.

ASSEMBLY THEOREM status: BLOCKED as a c-induction from the
integrated case statements; stopped at the last green append
(rfind) per protocol, no forced assembly. Exact mismatches:
(1) comp: integrated bound is PhiCompEnv (sum of PsiEnv envelope
terms), which does not imply <= Phi F (.comp cf cg) x (min of
PhiRec/PhiPsi/Bnd) — envelope sum is not componentwise dominated
by the min-form components in any banked lemma;
(2) prec: integrated bound is PhiP, whose rfind' clause differs
from banked PhiStep — no banked PhiP-vs-PhiRec/Phi comparison;
(3) rfind: discharged bound is PhiRfindTerm (banked Phi) cf x G,
whereas banked PhiStep rfind' clause is the PhiAuxStep/PhiAux
EBSumOfC form — no banked identification of the two terms.
The pair step alone does assemble (Phi_pair_sound from
componentwise IHs). Note the banked file already contains the
forall-c assembly by its own route: eval_empty_le_Phi /
tmCost_empty_le_Phi (via eval_empty_le_PhiRec_aux + psi_bound +
query_bound_prod), which is the Phi_full soundness statement;
what is blocked is re-deriving it from these four case sections.

Final full-file build: EXIT=0 serialized (see build log); all
printed axioms standard trio [propext, Classical.choice,
Quot.sound], 0 sorryAx.

No claim change: no claim beyond assembly (banked route) plus
the conditional substitutions already banked (ff95841a
PhiSubst); persistence UNKNOWN full sense; minimum stays 7. No
filler claim, no P=NP or P-neq-NP claim.
