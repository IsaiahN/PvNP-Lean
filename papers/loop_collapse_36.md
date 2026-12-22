# WATSON loop collapse_36 - PHASE 2 fortify (post-verdict fill-in, synthesis_verdict_02 residue item 2, classification A2 numeric majorant term): sharp numeric bounds PROVED kernel relative to uniform fuel bound P (stopSumB3_le numeric budget bound; Env5sharp3aux_le_numeric (v+1)*W^(3^d)*(sqrtF+4)^d*(P+1) under uniform prevE<=P, no Env5aux majorant; Bsup3 numeric relative bound; Ba^/Bg^ max-envelope numeric bounds relative to P; prec comparison closed form relative to P). UNCONDITIONAL comparison at K=3d+4 FAILS: P_F undischarged and exponent 3^codeSize is doubly-exponential vs altQ d exponential; precSatCode sharp numeric route worse than loop_35 Env5aux route (d0=4 sharp3 / d0=2 Psi-v5 banked routes unchanged); no saturation family (banked actuals gap-side). Verdict UNKNOWN, minimum stays 7. No P=NP/P!=NP claim (classification scope only).

PHASE 2 LABEL: post-verdict fill-in per synthesis_verdict_02
residue item 2 / REMAINING_TASKS.md Phase 2 (main session
signal after collapse_35 stop; P VS NP verdict settled
elsewhere, this loop is classification A2 only).

ZOOM DECISION: numeric-majorant stratum. The exact term
from loop_35 (Ba^/Bg^/Bsup3 numeric bounds still through
Env5 majorant) is attacked with sharp-native numeric
bounds: stopSumB3 budgets bounded numerically, aux
values bounded by exponentiation in depth only.

DOMAIN CENSUS (per object, never averaged):
- D1 stopSumB3 numeric bound (kernel):
  `stopSumB3_le`: forall F d c x, stopSumB3 F d c x
  <= (2d+3)*(sqrtF+1)^(d+2) (loop_32 stopSumB_le
  pattern; prec case via max_le_iff + maxUpTo_le at
  bound F-1 with explicit le_trans intermediate;
  rfind case identical telescope count).
  `Env5sharp3_precV_le` (kernel): V-range budgets
  V g = max(stopSumB3 g D cf fst, maxUpTo stopSumB3
  g D cg (g-1)) <= (2D+3)*(sqrtF+1)^(D+2) for g<=F.
- D2 sharp aux numeric bound (kernel):
  `Env5sharp3aux_le_numeric`: under uniform
  prevE c y <= P (all c,y), forall d c x v with
  codeSize c <= d:
  aux prevE F d c x v <= (v+1)*W^(3^d)*(sqrtF+4)^d*(P+1),
  W=4x+4F+3. Induction on d: subcall inputs bounded
  W_y <= W_x^2 (fst/snd<=x; cg/comp inputs <=x+F;
  rfind pair fst (snd+k) via pair_le_sq_add +
  (4x+4F+3)^2 = 4*(2x+F+1)^2 + positive remainder);
  exponent doubling 3^(d+1)=3*3^d absorbs factor 2
  per clause (four-factor mul4_le with ring
  regrouping); prec main term via (snd+1)<=W and
  4<=sqrtF+4, prev EBSum <= (snd+1)*P, doubled
  inequalities closed by omega on atoms.
  NO Env5aux term anywhere in the chain.
- D3 Bsup3 numeric bound (kernel, relative):
  `Env5sharp3aux_nestedRfind_le_numeric`: under
  loop_35 nested hpE (prevE <= Env5 (F-1) form,
  retained from Env5sharp3aux_nestedRfind_le
  statement) AND uniform hp (prevE<=P):
  aux (nestedRfind delta cf) x v
  <= (v+1)*W^(2*3^(codeSize cf))*(sqrtF+4)^(codeSize cf+1)*(P+1)
  for all delta (Bsup3 maxUpTo terms bounded via D2
  at visited pair inputs, W_pair <= W_x^2 lemma).
- D4 Ba^/Bg^ numeric bounds (kernel, relative):
  `Env5sharp3_Ba_le_numeric`: Ba^ F
  <= (F+1)*((Vnum+1)*W_fst^(3^D)*(sqrtF+4)^D*(P+1)),
  Vnum=(2D+3)*(sqrtF+1)^(D+2), D=size cf+size cg.
  `Env5sharp3_Bg_le_numeric`: Bg^ F
  <= (Vnum+1)*(8F+3)^(3^(size cg))*(sqrtF+4)^(size cg)*(P+1).
  Both under hpU: forall g<=F, forall c y,
  Env5sharp3 (g-1) c y <= P (uniform fuel bound,
  NOT discharged — see Verdict).
  `Env5sharp3_prec_le_numeric_closed` (kernel,
  relative): Env5sharp3 F (prec cf cg) x
  <= (F+snd+2)*2^snd*(Ba^num + Bg^num) via loop_35
  Env5sharp3_prec_le_closed's + D4 add_le_add.
  Synthesis trigger pattern matched in form
  (EnvPrec3'-style composition + composed closed
  form); deviation named: composition is relative
  to hpU/P, not unconditional.
- D5 reps validation: precSatCode via sharp3
  (loop_35, d0=4) and via Psi-v5 (loop_32, d0=2)
  unchanged; sharp numeric Ba^ bound at precSat
  rep is WORSE than loop_35 Env5aux route
  ((12s+11)*(6s+1)) — Vnum at D~6s, F=12s+10 is
  (12s+3)*(sqrt(12s+10)+1)^(6s+2), vastly larger;
  Env5aux route retained for that rep. nestedRfind
  reps: banked actuals (K,3) unchanged; D3 bound
  is relative (hpE+hpU), not a new attainment.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-35. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: stopSumB_le (loop_32), Env5sharp3aux def +
  Env5sharp3aux_nestedRfind_le + closed's (loop_35),
  Env5sharp3_prec_le_closed's (loop_35), pair_le_sq_add,
  snd_sq_le_pair, fst_le_sqrt_of_pair_le,
  stopIdx_le_sqrt_rfind, EBSumOfC_le (banked).
- papers/loop_collapse_32.md.._35.md; REMAINING_TASKS.md
  Phase 2; synthesis_verdict_02 residue item 2 (as tasked).
- SquaredBoundShadow/ClockFreePhiShadow/TransferT4BindShadow
  untouched (sibling rooms; not staged).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- stopSumB3_le + precV bound: PROVED kernel (D1).
  Aux numeric bound under uniform P: PROVED kernel
  (D2, no Env5aux majorant). Bsup3 numeric relative
  bound: PROVED kernel (D3). Ba^/Bg^ numeric relative
  bounds + prec comparison relative to hpU/P:
  PROVED kernel (D4).
- Comparison (insertion at K=3d+4): FAILS
  unconditionally, for two named reasons:
  (i) hpU/P undischarged: uniform bound
  forall g<=F forall c y, Env5sharp3 (g-1) c y <= P
  is false for any fixed P (Env5sharp3 (g-1) c y
  grows with y via cg/prec inputs), and discharging
  it fuel-by-fuel reintroduces a fuel product
  ((bud+1)*W^(3^size)*B^size)^F — the telescope
  elimination of the fuel product is the remaining
  formalization;
  (ii) exponent growth: even with P discharged
  fuel-wise, bound ~ W^(3^codeSize) is
  doubly-exponential in codeSize, hence at
  K=3d+4 (codeSize up to ~3d+4) vastly exceeds
  altQ d (~3^(4d) lower bound banked); the
  numeric bounds proved here are therefore
  insufficient for Psi-v5(K) < altQ d forall codes.
  No saturation family found either (banked kernel
  actuals gap-side loops_15-35; precSatCode/
  nestedRfind reps consistent, D5).
- General GAP-PERSISTS (minimum 6): NOT proved.
  Exact remaining terms: (i) uniform fuel bound
  P_F discharge via telescope (prevE prec terms
  bounded at same fuel by Bsup-style visited
  maxUpTo, not fuel induction); (ii) exponent
  reduction 3^d -> O(d) in aux numeric bound
  (telescope sum (min(stopIdx,v)+1)*Bsup form
  instead of W^(3^d) product form) sufficient
  vs altQ at K=3d+4. Minimum stays 7. No filler
  claim, no P=NP/P!=NP claim.
- Build: serialized via global build-slot wrapper
  (owner=collapse; $env:PSNativeCommandUseErrorActionPreference
  =$false inside command). Kernel EXIT=0, 0 errors,
  0 sorryAx, axioms standard trio printed for new
  theorems (stopSumB3_le, Env5sharp3aux_le_numeric,
  Env5sharp3aux_nestedRfind_le_numeric,
  Env5sharp3_precV_le, Env5sharp3_Ba_le_numeric,
  Env5sharp3_Bg_le_numeric,
  Env5sharp3_prec_le_numeric_closed; mul4_le /
  W_le_sq_of_le / W_pair_le_sq / pow3_le_of_Wle
  transitive); no native_decide added. Sister files
  untouched. Build logs deleted after use.
  Iteration fixes this loop (3 builds): explicit
  le_trans intermediate in stopSumB3_le prec case,
  explicit ih input in aux comp case, Ba fuel-g
  factors (W and sqrt) in place of le_rfl/hf.

REMAINING: telescope discharge of uniform fuel
bound P_F (prevE prec terms via Bsup3 visited
accounting at same fuel), exponent-linear aux
numeric bound (3^d -> O(d)) sufficient at
K=3d+4 closing Psi-v5(K) < altQ d forall codes
(minimum 6), or a saturation family with kernel
attainments; altCode empty exact actuals;
small-T depth-3 actuals; linear-clock persistence.

Closures searched: stopSumB3 numeric bound (kernel
D1); sharp aux numeric bound no-Env5 (kernel D2);
Bsup3 numeric relative bound (kernel D3);
Ba^/Bg^ numeric relative bounds (kernel D4);
prec comparison relative to P (kernel D4);
unconditional K=3d+4 comparison (FAILS, named
terms i/ii above); saturation families (none found).
