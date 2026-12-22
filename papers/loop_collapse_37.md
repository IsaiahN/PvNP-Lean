# WATSON loop collapse_37 - PHASE 2 fortify (post-verdict fill-in, classification A2 residual): P_F telescope PROVED kernel in range form (Env5sharp3aux_le_numeric_tel: uniform prevE<=P replaced by visited-range bound prevE c y<=P for y<=W^(3^d), W=4x+4F+3, via hpmono monotonicity + direct hpY at prec EBSum visited inputs); uniform-P obstruction PROVED kernel (Env5sharp3_prec_query_not_uniform: forall P exists m, P < Env5sharp3 2 (prec query query) (pair 0 m) >= 2(m+1) — no input-independent P_F exists, range form is best possible of this shape); exponent envelope route CLOSED kernel (pow4_gt_altQ: altQ d < 4^d for d>=4 via altQ<3^(d+1); envelope_ge_pow4: 4^D <= any loop_36-form envelope bound (Vb+1)*Wb^(3^D)*(sqrtF+4)^D*(P+1) with Wb>=1; envelope_ge_altQ: altQ d < that envelope at D=3d+4, F=3d+4, forall Vb Wb P — envelope product bounds exceed altQ at clock scale, W^(3^D) factor even larger); visited-charging O(d)-exponent bound NOT proved (functional sharp3 route remains); comparison UNKNOWN, minimum stays 7. No P=NP/P!=NP claim (classification scope only).

PHASE 2 LABEL: post-verdict fill-in per synthesis_verdict_02
residue item 2 continued (loop_36 deviations i/ii attacked
here: (i) P_F telescope, (ii) exponent/envelope closure).

ZOOM DECISION: telescope-vs-envelope stratum. prevE is
charged only at visited inputs (prec EBSum inputs
pair fst j <= current input <= visited range), and
envelope product bounds are shown to exceed altQ
asymptotically, closing that route.

DOMAIN CENSUS (per object, never averaged):
- D1 telescope aux bound (kernel):
  `Env5sharp3aux_le_numeric_tel`: forall d c x v,
  codeSize c <= d ->
  (forall c y, y <= (4x+4F+3)^(3^d) -> prevE c y <= P) ->
  aux prevE F d c x v
  <= (v+1)*(4x+4F+3)^(3^d)*(sqrtF+4)^d*(P+1).
  Proof: loop_36 induction with hpmono (range
  monotonicity y <= W^e, e<=3^(d+1)) for pair/comp
  same-input subcalls; subcall hp transported via
  pow3_le_of_Wle (W_sub <= W_x^2 -> range exponent
  2*3^d <= 3^(d+1)) for comp-cf/prec-cf/prec-cg/
  rfind-pair inputs; prec EBSum inputs charged
  directly by hpY at pair fst j <= x <= W^(3^(d+1))
  (hpairle). Uniform-P discharged to visited range;
  instantiation P := maxUpTo over y<=Y of
  Env5sharp3 (F-1) c y (per encountered code) is
  available in principle but NOT formalized as a
  theorem here (named instantiation route only).
- D2 uniform-P obstruction (kernel):
  `Env5sharp3_prec_query_not_uniform`: forall P,
  exists m, P < Env5sharp3 2 (prec query query)
  (pair 0 m). Proof: m:=P; snd(pair 0 P)=P;
  cf query aux=1, cg maxUpTo>=1 via le_maxUpTo at
  z=0; aux prec clause >= (P+1)*2 > P. Hence no
  finite input-independent P_F bounds
  Env5sharp3 (F-1) at fuel>=2 even for the fixed
  code prec query query: uniform form of D1's
  hypothesis is impossible, range form necessary.
- D3 envelope closure (kernel):
  `pow4_gt_altQ`: forall d>=4, altQ d < 4^d
  (altQ_lt_pow3_succ banked: altQ<3^(d+1);
  3^(d+1)<=4^d by Nat.le_induction from d=4).
  `envelope_ge_pow4`: forall Vb Wb F P D with
  1<=Wb, 4^D <= (Vb+1)*Wb^(3^D)*(sqrtF+4)^D*(P+1)
  (each other factor >=1; (sqrtF+4)^D>=4^D).
  `envelope_ge_altQ`: forall d Vb Wb P (1<=Wb),
  4<=d -> altQ d < envelope expression at
  D=3d+4, F=3d+4. Consequence: every bound of
  loop_36 envelope form (product of >=1 factors
  including (sqrtF+4)^D or W^(3^D), D=codeSize
  sum at clock size 3d+4) exceeds altQ d for
  d>=4 (W^(3^D) factor alone >= 3^(3^D) >> altQ;
  record growth comparison: altQ d < 3^(d+1),
  single-exponential factor (sqrtF+4)^D >= 4^D
  already single-exponential base 4 exponent
  3d+4, doubly-exponential after W^(3^D)).
  Envelope route therefore CANNOT prove
  Psi-v5(K) < altQ d at K=3d+4 for d>=4: closed.
- D4 reps: precSatCode sharp3 d0=4 (loop_35) and
  Psi-v5 d0=2 (loop_32) unchanged; envelope
  closure does not touch banked actuals
  (precSatCode (K,0), nestedRfind (K,3) gap-side);
  no saturation family found or claimed.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-36. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: Env5sharp3aux_le_numeric (loop_36),
  Env5sharp3aux def + prec clause (loop_35),
  altQ_lt_pow3_succ + altQ_eq (banked),
  pair_mono_local / Nat.pair_unpair (banked),
  pow3_le_of_Wle / W_le_sq_of_le / W_pair_le_sq (loop_36).
- papers/loop_collapse_35.md.._36.md; REMAINING_TASKS.md
  Phase 2 (as tasked).
- Sibling rooms' files untouched, not staged.
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- P_F disposition: telescope range form PROVED
  kernel (D1); uniform input-independent P_F
  PROVED IMPOSSIBLE kernel (D2, exact obstruction:
  Env5sharp3 2 (prec query query) (pair 0 m)
  >= 2(m+1) unbounded in m). Fuel-descent
  instantiation with per-code maxUpTo P_Y named,
  not formalized.
- Exponent result: envelope-closure PROVED kernel
  (D3): loop_36-form envelope bounds exceed altQ d
  for all d>=4 at clock size D=3d+4 (forall
  Vb Wb>=1 P) — envelope route closed. Visited-
  charging O(d)-exponent bound (aux <=
  (v+1)*(poly(F,x))^(O(d))*(P-free)) NOT proved;
  remaining level is the functional sharp3 route
  (telescope sums stopSumB3/BudOk3 charging visited
  outputs at same fuel, loop_31/33 cumulation),
  not product envelopes.
- Comparison: UNKNOWN, minimum stays 7. No
  saturation family. Exact remaining terms:
  (i) visited-charging telescope bound with O(d)
  exponent instantiated at Env5sharp3 (prevE =
  Env5sharp3 (F-1) charged via D1 range form with
  per-code maxUpTo P_Y, then compared vs altQ);
  (ii) P_Y instantiation formalization. No filler
  claim, no P=NP/P!=NP claim.
- Build: serialized via global build-slot wrapper
  (owner=collapse; PSNative stderr pref false
  inside command). Kernel EXIT=0, 0 errors,
  0 sorryAx, axioms standard trio printed for new
  theorems (Env5sharp3aux_le_numeric_tel,
  Env5sharp3_prec_query_not_uniform, pow4_gt_altQ,
  envelope_ge_pow4, envelope_ge_altQ; mul4/W helpers
  transitive from loop_36); no native_decide added.
  Build logs deleted after use. Iteration fixes
  (3 builds): paren counts at ih hp arguments,
  hz2 ordering in cgmax, envelope calc regrouping
  without rw[< -one_mul] rewriting RHS factors,
  Wb>=1 hypothesis for envelope_ge_pow4.

REMAINING: functional sharp3 telescope bound
(visited-output charging at same fuel, exponent
O(d), P_Y instantiated per code via maxUpTo over
visited inputs) closing Psi-v5(K) < altQ d at
K=3d+4 (minimum 6), or saturation attainments;
altCode empty exact actuals; small-T depth-3
actuals; linear-clock persistence.

Closures searched: P_F telescope range discharge
(kernel D1); uniform-P impossibility (kernel D2);
envelope>=altQ closure (kernel D3); visited-
charging O(d) exponent bound (NOT proved, named);
saturation families (none found).
