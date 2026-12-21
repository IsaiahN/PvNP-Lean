# WATSON loop collapse_09 - Path A item 2 continued: EBsum sum-form defined and proved sound (kernel, all constructors); exact on rfindNest and still crosses altQ (bound-form), actual rfindNest empty queries = 1 (kernel); persistence UNKNOWN

QUESTION: replace EB maxima over guard ranges by sums over
guard-admissible step inputs (EBsum), prove
eval_empty_le_EBsum by fuel induction, verify the key
arithmetic sum_{j<=sqrt F} (j+2) <= 4(F+1), and compute
Phi^sum at the loop_08 crossing witness
pair (rfindNest (3d+1)) zero at fuel 3d+4 against
altQ d = (5*3^d-1)/2, distinguishing bound-crossing from
construction-crossing via actual rfindNest empty queries.

DOMAIN CENSUS (per object, never averaged):
- D1 EBSumOfC infrastructure (KERNEL): finite sums over
  z<=B (`le_EBSumOfC`, `EBSumOfC_mono_B/f/le`,
  `EBSumOfC_congr`, `EBSumOfC_succ_split`:
  EBSumOfC g (B+1) = g 0 + EBSumOfC (shift g) B,
  `EBSumOfC_shift_le`: shifted subrange sum <= full sum
  for m<=B, `EBSumOfC_const`). Key arithmetic (KERNEL):
  `sum_j2_le`: EBSumOfC (fun j=>j+2) B <= (B+1)*(B+2);
  `sum_j2_sqrt_le`: for 1<=F,
  EBSumOfC (fun j=>j+2) (sqrt F) <= 4*(F+1), via
  Nat.le_sqrt.mp le_rfl giving (sqrt F)^2 <= F.
- D2 EBsumStep/EBsum definition: leaves 1; pair = sum of
  components; comp = EBsumStep cg x + min (EBSumOfC
  (EBsumStep cf) (vBoundU (F+1) cg x)) (Bnd cf (F+1))
  (same min as EB, sum inside); prec = (snd x+1)*
  EBsumStep cf (fst x) + double sum over rounds
  j<=snd x and intermediates i<=sqrt F of EBsumStep cg
  (pair (fst x) (pair j i)) + prev (prec cf cg)
  (pair (fst x) (snd x-1)) (exact recursive input, not a
  max); rfind' = EBSumOfC (fun j => EBsumStep cf
  (pair (fst x) j)) (sqrt (F+1)) (safe over-approx of
  actual steps m..res). EBsum fuel-recursive as EB.
  Monotonicity (KERNEL): EBsumStep_mono (prev/fuel),
  EBsum_mono_step, EBsum_mono_le.
- D3 soundness per constructor (`eval_empty_le_EBsum_aux`,
  `eval_empty_le_EBsum`, `tmCost_empty_le_EBsum`, all
  KERNEL): leaves/pair/comp as EB (comp min via
  le_EBSumOfC over the vBoundU range + Bnd).
  * prec: rounds use the exact recursive term
    EBsum F (prec cf cg) (pair a m) from the fuel IH
    (snd-1 = m); cg round term at (m,i) bounded by the
    double sum via le_EBSumOfC twice (j=m<=snd, and
    i<=sqrt F from i*i<=pair m i<=pair a (pair m i)<=F,
    sq_le_pair_right + le_pair_right + guard). Closes.
  * rfind': shifted-sum auxiliary inside the proof:
    qr <= EBSumOfC (fun k => EBsum (F+1) cf
    (pair a (m+k))) (sqrt(F+1)-m), by induction on fuel:
    first step term at k=0, recursive sum split by
    EBSumOfC_succ_split (needs m<sqrt(F+1), from
    m+1<=res<=sqrt in the continuing branch), transported
    to the full range sum by EBSumOfC_shift_le. Closes.
- D4 Phi^sum on the crossing witness (KERNEL exact):
  `EBsum_rfindNest_eq`: for 1<=G, all a m,
  EBsum G (rfindNest k) (pair a m) = (sqrt G + 1)^k.
  Reason: the rfind' sum at each level ranges over
  j<=sqrt G of terms depending only on fst=a (same a at
  every level), so each level multiplies by (sqrt G+1)
  exactly (EBSumOfC_const). `EBsum_rfindNest_crossing`:
  for all d>=1, altQ d < EBsum (3d+4)
  (pair (rfindNest (3d+1)) zero) 0, since the value is
  (sqrt(3d+4)+1)^(3d+1) >= 3^(3d+1) > altQ d
  (27*3^d <= 3^(3d+1), 2*altQ+1=5*3^d). So Phi^sum >=
  altQ at every d>=1 on this witness: no d0 for
  GAP-PERSISTS from the range-sum form. Bound-crossing.
- D5 construction-crossing test (KERNEL exact, negative):
  `rfindNest_empty_eval`: for 1<=G,
  OEvalnQ empty G (rfindNest k) 0 = some (0,1) for all k
  (induction on k: level stops at first step since the
  predicate value is 0; innermost query is the only
  query). `tmCost_rfindNest`: tmCost = (G,1). Actual
  empty attainments of rfindNest are 1, far below altQ:
  no saturation family from this witness. The range sum
  over-counts because visited step inputs from m=0 are
  just {0} at every level, while EBsum ranges over all
  j<=sqrt G independently per level.
- D6 corrected form named: exact-step sums over visited
  inputs j in [m, res] with res the actual stopping
  index of the predicate out0Val cf (pair a .), i.e. the
  bound must be indexed by the predicate hitting
  structure (sister sqbound_07 phiSum sums exact search
  steps phi m + phiSum phi (m+1) d for their triangular
  predicate; their hitDepth/coordinate-depth analysis
  says the stopping index is where the depth lives).
  A usable top-level invariant needs res bounded via
  predicate structure (spine/hitting depth), not via
  the guard res<=sqrt F alone. Not formalized here.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05/06/07/08. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Git log this loop: sister sqbound_07 landed
  (commit 7da849ea: prec rounds lemma kernel, inner
  rfind'(prec right query) evaluation + outer comp
  triangular composition with phiSum kernel; general
  pair induction obstructed on their side by syndetic
  simultaneous-zero counterexample). Read in
  SquaredBoundShadow.lean lines 2671-2914 region via
  grep hits and the phiSum definition (lines 2892-2894):
  phiSum phi m (d+1) = phi m + phiSum phi (m+1) d
  (exact visited-step summation). Their record file
  itself was not opened beyond the commit message.
  NOT FOUND here refers to that record, never ABSENT.
- Own file: EB/EBstep (loop_08) as template, sqCode_eval
  and rfindNest/codeSize_rfindNest (loop_07/08),
  spine_depth_guard (loop_06), eval_succ_guard_local,
  sq_le_pair_right, le_pair_right, pair_eq_local.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per item):
- EBsum: DEFINED, monotone, SOUND for all constructors
  (kernel D2/D3). Key arithmetic sum_j2_sqrt_le proved
  (kernel D1).
- Phi^sum vs altQ on the loop_08 witness: CROSSES for
  all d>=1 (kernel exact value (sqrt(3d+4)+1)^(3d+1),
  D4). Range-sum form still too weak for GAP-PERSISTS;
  no explicit d0 exists for this form on this witness.
- Construction-crossing: REFUTED for this witness
  (kernel D5: actual empty queries = 1). Bound-crossing
  and construction-crossing are distinct, as in loop_08;
  neither GAP-PERSISTS nor DERIVED-ABOVE-B0 follows.
- OVERALL: persistence UNKNOWN both directions. The
  remaining lemma is now the exact-step form (D6):
  q_empty(c,x,F) <= EBexact F c x where rfind'/prec
  sums range over visited step inputs only, with the
  stopping index res bounded by predicate hitting
  structure (spine depth / hitDepth-style measure), and
  EBexact (3d+4) c 0 < altQ d for all size-(3d+4) codes
  c at some explicit d0. Minimum stays 7
  (RichPad-level collapse only).
- Build: `lake env lean BothCollapseShadow.lean` EXIT=0, 0
  sorryAx. New theorems kernel standard trio
  (`EBSumOfC_shift_le`, `sum_j2_sqrt_le`, `EBsum_mono_le`,
  `EBsum_rfindNest_eq`, `EBsum_rfindNest_crossing`,
  `rfindNest_empty_eval`, `tmCost_rfindNest`,
  `eval_empty_le_EBsum_aux`, `eval_empty_le_EBsum`,
  `tmCost_empty_le_EBsum`); earlier native chunks
  unchanged (disclosed in file header). Design/shadow
  only: no filler existence claimed, no P=NP or P!=NP
  claim, no circuit lower bound. SlotIIAtom, docs,
  sister files untouched (sqbound_07 read via grep/
  phiSum, nothing edited or imported).

REMAINING: EBexact exact-step invariant with stopping
index bounded by predicate hitting structure (single
named lemma above); M1 comp-cf-position prec heads in
step form; [n+1,n+8] excess classification; general
gated family kernel theorem; even-K interval union;
linear-clock persistence.

Closures searched: EBsum range-sum form (defined,
monotone, sound all constructors; exact on rfindNest,
crosses altQ all d>=1 kernel; actual witness queries 1
kernel); key sum arithmetic at sqrt F (kernel);
shifted-sum rfind auxiliary (kernel). Not searched:
EBexact visited-step sums with hitting-index bounds
(named D6); actual empty spectra beyond rfindNest;
[n+1,n+8] at x>0 representations.
