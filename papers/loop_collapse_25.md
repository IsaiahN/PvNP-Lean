# WATSON loop collapse_25 - ZOOM successful-trajectory stratum: prev-chain joint (fuel,snd) envelope formalized (EBprecG_le_sum decomposition + EnvPrec recursion + Psi-v4_prec_le_EnvPrec + closed form EnvPrec <= 2^(2m+3)*(Bf+Bg), kernel) and rfind visited envelope (Psi-v4_rfind_le <= (sqrt F+1)*B given EBT2 visited budget B, kernel; pair<= (a+j+1)^2 components <= sqrt B kernel); straight-prec corollary kernel; general forall-codes Phi^v4 < altQ at K=3d+4 still NOT proved - exact remaining terms: budget recursion for nested prec cf/cg (Bf/Bg from EnvPrec at visited fst/snd-descended inputs) and EBT2 visited budget B at clock scale; no crossing/saturation family found; minimum stays 7

DIAL-OR-ZOOM DECISION: ZOOM (structural). The envelope
must live on successful-trajectory visited inputs
(guard-bounded pair inputs, snd/fuel decreasing along
the prev chain), not on uniform constants. Loop_24's
named terms (i) prev-chain joint envelope and (ii)
rfind visited envelope are formalized below in
uniform-budget form; their clock-scale budget
recursions remain open (exact terms in VERDICT).

DOMAIN CENSUS (per object, never averaged):
- D1 prev-chain decomposition (kernel):
  `EBprecG_le_sum`: given U cf <= Bf, U cg <= Bg
  pointwise, EBprecG U prev F' cf cg a m
  <= (m+1)*(Bf+Bg) + sum_{j<m} prev (prec cf cg) (pair a j)
  (EBSumOfC (m-1) inclusive form). Proof mirrors loop_23
  `EBprec_query_le_sum`: induction on m; guarded cg term
  <= Bg by split on the guard; prev sum splits at the
  top level (rfl EBSumOfC step). This is the exact
  prev-chain term of loop_24: m+1 level charges at
  visited cf input a, cg rounds at guarded round
  inputs, prev terms at snd levels 0..m-1, fuel F-1.
- D2 joint envelope (kernel): `EnvPrec Bf Bg F m`
  recursive on (fuel, snd): EnvPrec .. 0 _ = 0;
  EnvPrec .. _ 0 = Bf (EBprecG base = U cf a);
  EnvPrec .. (F+1) (m+1) = (m+2)*(Bf+Bg)
  + sum_{j<=m} EnvPrec .. F j — prev at fuel F with
  snd j <= m (both coordinates decrease along prev).
  `Psi-v4_prec_le_EnvPrec` (kernel): if cf/cg Psi-v4
  budgets Bf/Bg hold forall fuels/inputs, then
  Psi-v4 F (prec cf cg) (pair a m) <= EnvPrec Bf Bg F m
  forall F a m (fuel induction; cf/cg via Psi-v4aux_eq
  at fuel F+1; EBprecG_le_sum at level m+1; prev sum by
  EBSumOfC_mono_f + fuel IH).
  Closed form (kernel): `EnvPrec_le_pow`
  EnvPrec Bf Bg F m <= 2^(2m+3)*(Bf+Bg) forall F m, via
  geometric prev sum `EBSumOfC_pow4_add_le`
  (sum_{j<=m} 2^(2j+3)*U + (m+2)*U <= 2^(2m+5)*U,
  induction with pow_add term split). Exponential in
  snd only; fuel-free after m steps of prev descent.
  Corollary (kernel): `Psi-v4_prec_straight_le_pow` —
  straightB cf/cg (budgets codeSize cf/cg forall inputs
  by Psi-v4_straight_le) give
  Psi-v4 F (prec cf cg) (pair a m)
  <= 2^(2m+3)*(codeSize cf + codeSize cg).
  `Psi-v4_tpCode_le` <= 2t+1 (straight, kernel).
- D3 rfind visited envelope (kernel):
  `Psi-v4_rfind_le`: Psi-v4 F (rfind' cf) x
  <= (sqrt F + 1)*B provided EBT2 F cf <= B at every
  visited input pair x.unpair.1 (x.unpair.2 + k),
  k <= sqrt F. Proof: Psi-v4_rfind_eq (EBT2 stopIdx
  sum) + banked `EBSumOfC_le` ((stopIdx+1)*B) +
  `stopIdx_le_sqrt_rfind` (stopIdx <= sqrt F, loop_12).
  Visited-input geometry (kernel): `pair_le_sq_add`
  pair a j <= (a+j+1)^2; `fst/snd_le_sqrt_of_pair_le`
  pair a m <= B => a, m <= sqrt B (sq_le_pair_left/
  right + Nat.le_sqrt). So visited rfind inputs at
  clock scale: a <= sqrt B, snd+k <= sqrt B + sqrt F,
  pair <= (a+snd+k+1)^2 = O(F) at B,F <= K.
- D4 comparison status per family (kernel, banked +
  this loop): precChain1 <= 3*2^m-2 (loop_23/24,
  sharper than D2's 2^(2m+3)*2); precChain-nested
  < altQ forall d>=2 (loops_23/24); satCode < altQ
  forall s>=2 (loops_23/24); precSatCode Psi-v4
  <= 18s+3 < altQ(4s+2) (loop_24); straight prec
  <= 2^(2m+3)*(sizes) (D2 corollary: at clock
  m <= sqrt K, sizes <= K, bound 2^(2 sqrt K)*2K
  < altQ d for d>=d0 by kernel pow-vs-linear
  (`aux_pow8_exp`-shape; stated here as the D2 closed
  form, not separately kernel-checked at clock);
  rfindNest <= 1 (loop_24). Actuals unchanged GAP-side
  (loops_15/16/19/23/24 kernel). No Psi-v4 bound-form
  crossing family found this loop either: lower bounds
  remain linear in snd (Psi-v4_precChain1_ge, loop_24).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-24. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: EBprecG/Psi-v4 (loop_24), EBprec_query_le_sum/
  EBSumOfC_pow4 (loop_23, proof shapes reused),
  EBSumOfC_le/EBSumOfC_mono_f (loop_06ff),
  stopIdx_le_sqrt_rfind (loop_12), Psi-v4_precChain1_ge/
  _le, straightB_tpCode, aux_pow12_exp (loops_23/24).
- REMAINING_TASKS.md section A2 (scope/done-condition).
- papers/loop_collapse_19.md.._24.md.
- SquaredBoundShadow/ClockFreePhiShadow: read-only scope,
  not needed. Sources not opened: NOT FOUND, never ABSENT.

VERDICT (per item):
- (1) Prev-chain joint envelope: FORMALIZED kernel in
  uniform-budget form (D1/D2): EBprecG_le_sum +
  EnvPrec + Psi-v4_prec_le_EnvPrec + closed form
  2^(2m+3)*(Bf+Bg). Loop_24 term (i) is closed modulo
  budget recursion (below).
- (2) Rfind visited envelope: FORMALIZED kernel in
  budget form (D3): Psi-v4_rfind_le (sqrt F+1)*B +
  visited geometry. Loop_24 term (ii) closed modulo
  the EBT2 visited budget B at clock scale.
- (3) Comparison Phi^v4(K) < altQ forall d>=d0:
  NOT proved for arbitrary codes. GAP-PERSISTS
  (minimum 6) therefore not claimed; saturation
  (kernel attainment family >= altQ infinitely often
  in actual tmCost) also not found — actuals all
  GAP-side (D4). Exact remaining terms:
  (i') budget recursion: cf/cg budgets Bf/Bg at
  visited inputs (fst <= sqrt B, snd <= sqrt B
  descent along cf chains; guarded cg inputs
  <= F-1) derived from EnvPrec/Psi-v4 itself by
  induction on codeSize — the D2 theorem assumes
  uniform budgets, straight codes supply them
  (codeSize), nested prec codes need the joint
  (size, B, snd) recursion;
  (ii') EBT2 cf visited budget B at clock scale:
  EBT2 at pair a (snd+k), snd+k <= 2 sqrt K,
  a <= sqrt K — needs an EBT2 joint-snd envelope
  (EBT2 prec step form, loop_14 machinery is above
  altQ scale in uniform form).
  Minimum stays 7. Bound-crossing alone != saturation
  (loop_09 lesson); no filler claim, no P=NP/P!=NP.
- Build: serialized `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx, new theorems kernel standard trio
  (EBprecG_le_sum, EBSumOfC_pow4_add_le, EnvPrec_le_pow,
  Psi-v4_prec_le_EnvPrec, Psi-v4_prec_straight_le_pow,
  Psi-v4_tpCode_le, fst/snd_le_sqrt_of_pair_le,
  pair_le_sq_add, Psi-v4_rfind_le); no new native_decide
  (loop_21 EBonce chunk unchanged, disclosed there;
  loop_23 witness now kernel, loop_24). Sister files
  untouched.

REMAINING: joint (size, B, snd) budget recursion for
nested prec (D2 budgets from EnvPrec along cf chains
with sqrt-descent of fst/snd bounds); EBT2 visited
envelope at clock scale (joint snd form for EBT2,
max term over k <= sqrt F); clock-scale arithmetic
closing 2^(2 sqrt K)*poly(K) < altQ d in kernel;
altCode empty-oracle exact actuals; small-T depth-3
actuals; linear-clock persistence.

Closures searched: prev-chain decomposition + joint
(fuel,snd) envelope + closed form (kernel D1/D2);
rfind visited sum bound + visited geometry (kernel
D3); family comparisons incl. straight-prec closed
form (D4). Not searched: budget recursion (i');
EBT2 visited budget at clock (ii'); saturation
families (none found, actuals GAP-side D4).
