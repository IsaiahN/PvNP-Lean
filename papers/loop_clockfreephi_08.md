# Clock-free Phi increment 08: PhiAssembly by-cases target assembled (ZOOM), closed-form bound banked

Decision (dial-or-zoom): the loop_07 mismatches are structural
term-shape differences, so ZOOM: change the assembly target to a
by-cases bound built from the integrated variants, instead of
comparing them to the banked min-form Phi.  Comparison attempts
recorded below; neither direction is needed by, or claimed for,
the assembly.

PhiAssembly (new def, by cases on the code): leaves 0/0/0/0/1;
pair = sum of subcode PhiAssembly; comp = PhiCompEnv F cf cg x
(integrated envelope corollary); prec = PhiP F (.prec cf cg) x
(integrated PhiP variant); rfind' = PhiRfindTerm over
PhiAssembly itself, inlined as the stopIdx EBSumOfC over
PhiAssembly F cf at visited inputs (the lambda form
`PhiRfindTerm (fun c x G => PhiAssembly G c x) cf x F` fails
structural termination — the recursive call is under a binder at
an arbitrary code — the inlined sum recurses on the subterm cf;
`PhiAssembly_rfind` records the PhiRfindTerm form by rfl).

ASSEMBLY THEOREM (banked, kernel): eval_empty_le_PhiAssembly
(q <= PhiAssembly F c x from a successful empty evaluation) and
tmCost_empty_le_PhiAssembly ((tmCost ..).2 <= PhiAssembly F c x),
by code induction using the integrated case theorems: pair split
+ IHs; comp envelope corollary; prec PhiP theorem; rfind'
conditional theorem with its IH discharged from the code IH +
persistence (OEvalnQ_persist_le_rfind), mirroring loop_07d.

COMPARISON LEMMAS status: not proved, and obstructed in both
directions at the prec node — PhiP's prec cg-sum is over the
actual `out0Val (.prec cf cg) (pair fst j) F` arguments, whereas
PhiAuxStep's prec cg-sum enumerates `i <= sqrt F` at fixed fst
(and PhiAuxStep's comp clause is min(sum, Bnd) form): no
pointwise domination of PhiStepP (PhiP F) terms by PhiAuxStep
(PhiAux F) terms, nor conversely, in general.  Comp: PhiCompEnv
(envelope sum with erank exponents) vs min-form
Phi F (.comp cf cg) x (components incl. PhiPsi with
erank (.comp cf cg) = rank-max exponent): incomparable in
general.  The PhiAssembly target above is precisely the
reconciliation that avoids needing either comparison.

CLOSED-FORM BOUND (banked, kernel): PhiAssemblyEnv (recursive
envelope dominating every subcall input: comp cf-envelope
`max x (vBoundU F cg x)`, prec cg inputs via
`out0Val <= max (pair fst j) (vBoundU F (.prec ..) (pair fst j))`
with vBoundU at a prec head input-independent, rfind' visited
inputs via stopIdx <= sqrt F) and
PhiAssemblyBound F c x = codeSize c * 3^F *
(sqrt (Env F c x) + 3)^(rank c + 1) * 3^(rank c).
PhiP_le_PhiAssemblyBound (fuel+code induction; prec prev-fuel
term absorbed by the 3^F factor as three groups each <= Bound/3;
rfind' stopIdx count absorbed into the rank exponent) and
PhiAssembly_le_PhiAssemblyBound (code induction; comp via the
PsiEnv envelope terms, prec via the PhiP bound).

PhiSubst compatibility: MISMATCH (noted, not claimed compatible).
The ff95841a PhiSubst substitutions are about the banked
min-form Phi components (PhiPsi/Bnd crossings at actual
representatives, conditional sq1_cross-type inputs).
PhiAssemblyBound is a different closed form (recursive envelope,
extra 3^F and 3^rank factors): crossings/persistence for
PhiAssembly at the squared/product representatives would need
recomputation against PhiAssemblyBound; nothing here transfers
the PhiSubst conditional forms to PhiAssembly automatically.
The banked-Phi route (eval_empty_le_Phi) is unchanged.

Final full-file build: EXIT=0 serialized; all printed axioms
standard trio [propext, Classical.choice, Quot.sound], 0 sorryAx.

No claim beyond the assembly theorem as stated (PhiAssembly
soundness + closed-form bound above).  Persistence UNKNOWN full
sense; minimum stays 7.  No filler claim, no P=NP or P-neq-NP
claim.
