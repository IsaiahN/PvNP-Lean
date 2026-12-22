# WATSON loop collapse_28 - Env5 clock bound CLOSED in exponent form Env5 F c B m <= EnvY F B ^ (10^(codeSize c + 4)) for m <= sqrt B + F (kernel, via EnvY_reset_comp ^8 and EnvY_reset_rfind ^9 absorbed by cf<=d-1 slack); the closed form CROSSES altQ at the clock (EnvY itself >= altQ-scale and Env5 >= altQ on the nested-rfind clock family while Psi-v5 <= 1 there, kernel separation), so Env5 is too lossy at rfind nesting/reset exponents to close general forall-codes Psi-v5 < altQ; all kernel actuals remain GAP-side; verdict UNKNOWN, minimum stays 7

ZOOM (structural). Loop_27 left Env5 clock arithmetic
open. This loop first separates Env5 from Psi-v5 by a
kernel family (nested rfind: Psi-v5 <= 1, Env5 >= altQ
at the clock), then closes the Env5 clock bound in the
only form the resets allow — exponent base 10 in
codeSize (draft base 8 fails the rfind cf=d equality
case: 8*8^(d+3) does not fit under 8^(d+4)-scale slack
at cf=d; base 10 gives 8*10^(d+4) <= 10^(d+1+4)-1 from
cf<=d). The closed form crosses altQ: the loss is in
Env5's reset exponents, not in Psi-v5.

DOMAIN CENSUS (per object, never averaged):
- D1 EnvPrec2/mono infrastructure (kernel): 
  `EnvPrec_mono_budgets`, `EnvPrec_le_pow2`
  ((m+1)*2^m via EBSumOfC_succ_mul_pow sum identity),
  `EnvPrec2` (EnvPrec + (F+m+1)*2^m*(Bf+Bg), matching
  Env5's snd0 prev term), `Env5_prec_le_EnvPrec2`
  (Env5 prec node <= EnvPrec2 of cf/cg budgets at
  visited inputs), `Env5_mono`/`Env5aux_mono`
  (fuel/B/m monotonicity via Env5aux_mono),
  EBSumOfC_add_distrib/mul_right/lin_pow_le.
- D2 nested-rfind separation (kernel): `nestedRfind`
  family (rfind Nest over precChain1), 
  `nestedRfind_eval_zero`, `Psi-v5_nestedRfind_le_one`
  (Psi-v5 <= 1: stopIdx=0 at every level, recursive
  term charges smaller nest), `Env5aux_nestedRfind_ge`,
  `Env5_nestedRfind_ge`, and at the clock rep
  nestedRfind(3d+1) precChain1, x=0, K=3d+4:
  `Env5_nestedRfind_clock_ge` (Env5 >= altQ d for
  d>=2) vs `Psi-v5_nestedRfind_clock_lt` (Psi-v5 <= 1
  < altQ). Env5 overestimates Psi-v5 by an altQ-scale
  factor exactly at rfind nesting: the (sqrt F + 1)
  visited factor compounded over nest levels against
  Psi-v5's stopIdx=0 shortcut.
- D3 EnvY envelope (kernel): `EnvBase`
  ((B+F+2)*(sqrt B + sqrt F + 1)*2^(sqrt B+F)),
  `EnvX` (4*EnvBase*(F+2)*(B+F+2)), `EnvY`
  (EnvX*(sqrt F + 1)); factor lemmas EnvBase_pos/
  ge_pow/ge_mid/ge_lin/mono, EnvY_ge_X/base/four/mono/
  ge_sqrtBF/ge_Fm; sqrt_sq_le, sqrt_add_le.
- D4 resets (kernel): `EnvY_reset_comp`
  (EnvY F (F-1) <= EnvY F B^8: comp/cg B-reset to F-1
  absorbed in ^8 since EnvBase F (F-1) factors are
  bounded by EnvY F B components); `EnvY_reset_rfind`
  (EnvY F ((sqrt B + m + sqrt F + 1)^2) <= EnvY F B^9
  for m <= sqrt B + F: visited bound's sqrt is the
  base itself, Bv+ F + 2 and sqrt Bv + sqrt F + 1 and
  2^(sqrt Bv + F) each <= EnvY, product <= EnvY^5-ish
  components giving ^9 with the 4*(F+2)*(B+F+2)*
  (sqrt F+1) outer factors; exponent 9 not 8 — the
  factor count is 1+3+1+1+1+1+1 over the EnvBase
  triple).
- D5 clock bound (kernel): `Env5aux_bound_clock`
  (fuel induction on codeSize bound d; pair: exponents
  add via 10^(d+4)+1 <= 10^(d+1+4); comp: cg term
  exponent 10^(d+4) <= 10^(d+1+4)-1 and cf term via
  reset_comp ^8 absorbed by cf<=d-1 slack
  8*10^(d+3) <= 10^(d+1+4)-1; prec: main term
  (m+1)*(cf+cg budgets) <= EnvY^(10^(d+1+4)-1) via
  EnvPrec2 coefficient sums ((m+1)*2^m+(F+m+1)*2^m)
  bounded by EnvY powers and exponent gap, prev-sum
  <= EnvY^(10^(d+1+4)-1) via hsum2 coefficient bound);
  rfind: cf<=d gives 8*10^(d+4) <= 10^(d+1+4)-1 (the
  base-10 slack) times (sqrt F + 1) <= EnvY giving
  exponent 10^(d+1+4)); `Env5_bound_clock`:
  Env5 F c B m <= EnvY F B ^ (10^(codeSize c + 4))
  for m <= sqrt B + F (fuel induction, prevE=Env5 F,
  hp from IH + EnvY_mono, hpPrec from
  Env5_prec_le_EnvPrec2).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-27. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: EnvPrec/Env5/Env5aux (loop_25-27),
  Psi-v5 soundness + guarded mono (loop_27 Part B),
  EBSumOfC_mono_f_le/mul_right, pow_succ' form
  (a^(n+1) = a * a^n in this Lean).
- papers/loop_collapse_23.md.._27.md; REMAINING_TASKS A2.
- SquaredBoundShadow/ClockFreePhiShadow read-only scope
  (untouched; their uncommitted scratch not added).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Env5 clock bound in closed exponent form
  EnvY^(10^(codeSize+4)): PROVED kernel (D5).
  Resets EnvY_reset_comp ^8 / EnvY_reset_rfind ^9:
  PROVED kernel (D4). Env5 vs Psi-v5 separation at
  nested rfind clock family (Env5 >= altQ, Psi-v5 <= 1):
  PROVED kernel (D2).
- Comparison: closed form crosses altQ at the clock
  (EnvY F B at B,F <= K=3d+4 is altQ-scale, exponent
  10^(codeSize+4) only grows it; D2 explicit family
  Env5 >= altQ d, d>=2). No saturation family: Psi-v5
  actuals remain GAP-side on every tested family
  (banked kernel actuals loops_15-27; nestedRfind
  Psi-v5 <= 1 above).
- General GAP-PERSISTS (Psi-v5 (3d+4) c x < altQ d
  forall c x d>=d0): NOT proved. Exact remaining term:
  Env5 lossiness at rfind nesting/reset exponents —
  the base-10 exponent form loses a factor 8-9 per
  comp/rfind reset level against Psi-v5's clamped
  actuals; closing needs either a sharper envelope
  whose reset exponent is additive with base < 10
  (or size-aware visited bound replacing the uniform
  (sqrt F + 1) factor), propagated through the
  nestedRfind family where Env5/altQ >= 1 but
  Psi-v5 <= 1, or a Psi-v5 bound-form crossing family
  with kernel actuals deciding (none found; largest
  known Psi-v5 driver remains precChain1 lower bound
  2^m at snd m, clock m <= sqrt K << altQ). Minimum
  stays 7. Claiming 6 needs that sharper envelope;
  claiming saturation needs an attainment family —
  none exists in tested families (kernel actuals).
  No filler claim, no P=NP/P!=NP claim.
- Build: serialized `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx; axioms standard trio printed for
  new theorems (EnvPrec_mono_budgets, EnvPrec_le_pow2,
  Env5_prec_le_EnvPrec2, Env5_mono,
  Psi-v5_nestedRfind_le_one, Env5_nestedRfind_clock_ge,
  Psi-v5_nestedRfind_clock_lt, EnvY_reset_comp,
  EnvY_reset_rfind, Env5aux_bound_clock,
  Env5_bound_clock); no native_decide. Sister files
  untouched.

REMAINING: sharper-than-Env5 envelope closing
Psi-v5 < altQ forall codes at K=3d+4 (reset exponent
< 10 per level, or visited-bound factor sensitive to
stopIdx=0 shortcut as in nestedRfind), or Psi-v5
bound-form crossing family with kernel actuals;
altCode empty exact actuals; small-T depth-3 actuals;
linear-clock persistence; general gated family kernel
theorem.

Closures searched: EnvPrec2 joint envelope (kernel D1);
Env5/Psi-v5 nested-rfind separation (kernel D2);
EnvY factor/mono package (kernel D3); comp ^8 and
rfind ^9 resets (kernel D4); Env5 clock bound base-10
exponent form (kernel D5); base-8 draft (REFUTED by
rfind cf=d equality case, replaced by base 10).
Not searched: sub-10 reset exponent envelopes;
size-aware visited bounds; Psi-v5 crossing families
beyond nestedRfind/rfindPrecChain (none found).
