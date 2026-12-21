# WATSON loop collapse_06 - Path A item 2 continued: Out0 function + spine-depth guard proved; EmptyPhi invariant isolated, still UNKNOWN

QUESTION: (M1-general) head-sensitive rfind' steps through
pair/comp-headed predicates; (M2) empty-specific prec output
bound Out0 in (a,m); (M3-tail) fill [n+1,n+8] at (K,0) and empty
reach above 3n-1, for product clock s*(x+1). Endpoint as in
loop_collapse_05: EmptyPhi-style bound below altCode reach
(5*3^d-1)/2 at K=3d+4 would prove GAP-PERSISTS (minimum 6).

DOMAIN CENSUS (per object, never averaged):
- D1 Out0 function: actors evalB replica at budget
  F+codeSize c+1; currency empty output values. Anchors
  `out0Val`, `out0Val_spec` (kernel): successful empty eval
  output y equals out0Val c x F. No polynomial bound on out0Val
  uniform in code exists: iterated pair(succ,succ) outputs
  ~x^(2^depth) (direct computation), so Out0(a,m) polynomial
  with code-independent degree is FALSE; positional guard
  bounds (loop_collapse_05 D3) are the usable form.
- D2 spine depth: actors sdSpine (prec depth along spine:
  prec->cg, pair->max, comp->cg, rfind'->predicate); currency
  second-component guard. Anchors `sdSpine`,
  `sdSpine_pos_iff_spine` (1<=sdSpine iff precSpine, kernel),
  `spine_prec_eval_strong` (kernel: prec sub-evaluation at same
  second component with sdSpine equal to the whole code's),
  `spine_depth_guard` (kernel): successful eval of spine depth
  d>=1 at fuel F gives
  (m(x)-1)^(2^(d-1)) <= 2^(2^(d-1)) * (sqrt(sqrt F)+2),
  i.e. m(x) <= about F^(1/2^(d+1)). Proof by induction on code:
  at a prec node, the cg evaluation at pred=m-1 has second
  component pair(m-1,i) >= (m-1)^2, spine_prec_eval_strong
  extracts a depth-d prec evaluation there, guard IH applies.
- D3 M1-general status: steps through prec-spine predicates
  <= sqrt(sqrt F)+1 (loop_collapse_05, kernel). Through
  pair/comp heads whose prec subcode is evaluated at a
  transformed input (comp cf1 cg2 with prec in cf1): that prec
  evaluation has second component = unpair(out0Val(cg2,z)).2,
  bounded by guard/prec_iter only through the spine lemma when
  cg2 itself is spine; the remaining head case is exactly
  comp with prec in cf1 position and non-spine cg2 (named).
- D4 EmptyPhi candidate: Phi(c,x,F) := C*s_c*(m(x)+2)*(F+1)
  (F-factor form; the sqrt F form is FALSE: prec chain
  prec(rfind(pair (subFrom T) (prec succ tree))) at depth 3
  attains ~s*F^(7/8) against s*(m+2)*sqrt(F) ~ s*F^(9/16) at
  m ~ F^(1/16), PL computation this loop, guards checked:
  deepest iterations ~m^4 <= sqrt(sqrt F)). Phi at (K,0) would
  give 2C*K*(K+1) < altQ d for d>=8 (C=8: 12992 < 16402 at
  d=8; ratio altQ/Phi -> infinity). The induction for Phi
  fails at the prec cf-term with the naive IH: (m+1 copies of
  cf at a) needs q_cf(a) <= s_cf*(m(a)+2)*(F+1)/(sqrt(sqrt F)+2)
  (one sqrt(sqrt F) denominator per prec level), i.e. the
  invariant must carry depth: q <= C*s_c*(m(x)+2)^(2^-sd) *
  F^(1-2^-(sd+1)) form (exponent arithmetic in record analysis
  this loop; not formalized). The guard lemma D2 supplies
  exactly the m(x) <= F^(1/2^(sd+1)) input that invariant needs
  at prec nodes: cf copies at a have m(a) bounded by guard of
  cf's own success. Remaining formal step (single lemma):
  Phi-bound by induction on F with the depth-exponent
  invariant above, using D2 guard at prec nodes and D1 spine
  steps at rfind nodes. Not proved here.
- D5 [n+1,n+8] at (K,0): unchanged from loop_collapse_05
  (excess obstruction; no new construction this loop).
  Above 3n-1: gated instance (loop_collapse_05) stands.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_collapse_05.md` and this file's earlier sections:
  spine steps, guard coupling, gated instance, [n+1,n+8] gap.
  Prediction there: guard coupling (cg guard pair a (pair m i)
  <= F) is the mechanism limiting prec iterations. Corroborated
  and strengthened: D2 guard lemma iterates that guard down
  the spine to exponent 2^(d-1).
- Compiled probes this loop (PL replica): depth-2/3 prec(rfind)
  chains attaining ~s*F^(3/4) / ~s*F^(7/8) at guard-maximal
  parameters, refuting the sqrt F Phi form; F-factor Phi form
  not refuted by any probe this loop (worst observed ratio
  q/(s*(m+2)*(F+1)) bounded by small constants at tested sizes).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- (M1-general) PROVED for prec-spine predicates
  (loop_collapse_05). Remaining head case named: prec in
  comp-cf position with non-spine cg (D3); steps there are
  bounded by sqrt F + 1 (general) and by the D2 guard applied
  to the cf1 prec evaluation at transformed input.
- (M2) Out0 FORMALIZED (kernel): out0Val via evalB + spec.
  Uniform polynomial Out0 in (a,m) does not exist (D1);
  positional guard bounds are the correct form (loop_05 D3 +
  D2 guard lemma here). The Phi induction needs out0Val only
  through guard positions, where D2/D3 bounds apply.
- (M3-tail) [n+1,n+8] OPEN (excess obstruction, loop_05 D5
  stands); above 3n-1 gated instance stands (loop_05 D4).
- OVERALL: persistence UNKNOWN. The remaining lemma is now
  exactly: Phi-bound q_empty(c,x,F) <= C*s_c*(m(x)+2)*(F+1)
  at product fuel, by induction on F with depth-exponent
  invariant (D4) using D2 guard at prec nodes and D1/M1 spine
  steps at rfind nodes. The naive induction fails at the prec
  cf-term by a sqrt(sqrt F) factor (D4 computation); the guard
  lemma supplies the m(a) <= F^(1/2^(sd+1)) bound that closes
  that factor in the depth-exponent invariant. Formalizing
  that invariant (iterated-sqrt arithmetic in Nat) is the
  remaining step, not attempted to completion here.
  Minimum stays 7 (RichPad-level collapse only).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio (`out0Val_spec`,
  `sdSpine_pos_iff_spine`, `spine_prec_eval_strong`,
  `spine_depth_guard`); native chunks unchanged (disclosed,
  incl. gated_empty). Design/shadow only: no filler existence
  claimed, no P=NP or P!=NP claim, no circuit lower bound.
  SlotIIAtom, docs, sister files untouched (SquaredBoundShadow
  sqbound room live in parallel; its loop_sqbound_04 not
  opened this loop beyond status line).

REMAINING: depth-exponent Phi induction (single named lemma
above); comp-cf-position prec heads in M1; [n+1,n+8] excess
classification; general gated family kernel theorem; even-K
interval union; linear-clock persistence.

Closures searched: Out0 as function+spec (kernel); spine-depth
guard with exponent doubling (kernel); Phi candidate forms
(sqrt F form refuted by PL computation at depth 3; F form
unrefuted, induction obstruction located at prec cf-term).
Not searched: PhiF recursive tight bound + its bound proof
(attempted invariant analysis only, no PhiF definition landed);
comp-cf-position heads; [n+1,n+8] at x>0 representations.
