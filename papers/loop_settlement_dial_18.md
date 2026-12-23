# Loop settlement_dial_18: M7 finite-coherence PASS (non-uniform) + M8 overhead verdict (poly preserved, exponential shape iff a=0)

Scope: Tier C frontier link, M7/M8 test round. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_17 `8d980b0e`, clean for our files. Sources read
this room: SettlementShadow RouteAObject fields (:50-57) and
TM2TranslationHyp (:131-134) verbatim; SlotIIAtom §32
TM2SimByOCode (:4252-4261) and bridge theorem (:4267),
tm2_execute_translateCodeExt (:3790-3795).

## 1. M7 FINITE PRE-TEST: PASS finite coherence (non-uniform), exact k(N) for exhaustive evaluators

Finite test executed per census specification (dial_16 §2):
RouteAObject fields (code, fuel, polyFuel ∃k, clocked,
correct — SettlementShadow:50-57) restricted to lengths ≤ N.
Outcome: **simultaneously satisfiable at every finite N** —
two explicit witnesses, exact terms:
(a) Exhaustive-evaluator code (brute force over assignments):
fuel Θ(2^m · poly) on instances of length m; minimal exponent
k(N) = ⌈N / log₂(N+2)⌉ (recomputed): N=8→3, 12→4, 16→4,
20→5, 30→6, 50→9, 100→15. k(N) = Θ(N/log N) → ∞: no fixed k
works for exhaustive evaluators uniformly — exact failing
term for that code family.
(b) Hardcoded-table code (per-N code): answers for all
instances of length ≤ N tabulated (code size Θ(2^N) bits —
code size is *not* charged anywhere in RouteAObject fields),
binary-search evaluation fuel O(N²) comparisons·O(N) = O(N³):
k = 3 fixed works at this N (any N, with N-dependent code).
So finite coherence **PASS** with the exact tradeoff:
fixed k ⇔ code size 2^{Θ(N)} (table), poly-size code ⇔
k(N) = Θ(N/log N) (exhaustive) or unknown (smart code = M7
itself). Counting note (honest scope): no lower bound on
k(N) over *all* codes is proved — short poly-fuel codes for
length ≤ N would later extend... a single code working for
all N with fixed k is exactly RouteAObject inhabited = M7,
open. FiniteRouteA shape bound in Lean §24
(`FiniteRouteAHyp`: code/fuel/polyFuel_bounded/clocked_on/
correct_on at fixed (N,k); projection
`finiteRouteA_conditional`). Disposition: **finite PASS
(non-uniform in N), uniform = M7 open** — the pre-test the
census specified is passed in the only sense available
finite coherence, with the k(N)/code-size tradeoff as the
exact term replacing a naive PASS/FAIL.

## 2. M8 OVERHEAD-EXPONENT TEST: poly grade preserved (banked); exponential shape iff overhead exponent a=0

Banked statements read verbatim:
- §32 (SlotIIAtom:4252): TM2SimByOCode tm enc z :=
  ∃ chk q:Polynomial, ∀ c cfg t, tm2Run tm t (init enc c) =
  some cfg → halted → ∃ out qq, OEvalnQ … (q.eval (c.1+c.2))
  chk (pair c.1 c.2) = some(out,qq) ∧ (out=0 ↔ stk=[z]).
  Checker fuel is polynomial in the cost components,
  *independent of TM2 runtime t* — a checker, not a step
  simulator. Composition theorem (`TMConstructivePoly.of_tm2_of_sim`,
  :4267, banked kernel): TM2ConstructivePoly + simulations ⇒
  TMConstructivePoly at poly grade (poly∘poly = poly). So at
  polynomial grade the shape is **preserved by banked theorem**
  (direction: TM2-side exhibits checked in OCode).
- Opposite direction `tm2_execute_translateCodeExt` (:3790):
  ∃ tc (depending on c *and n* — non-uniform), eval preserved.
  No step-count bound in the statement: overhead exponent is
  not quantified there. Census field `TM2TranslationHyp`
  (SettlementShadow:131-134) as stated is fuel inflation on
  the *same* OCode code (`Clocked A.code (fuel2 x)` with
  HasPolyBound fuel2) — scope flaw recorded: it does not by
  itself move between machine models; the model move is in
  §32's checker direction + uniformity of tc.
Exponential-shape arithmetic (recomputed): estimator runtime
R = 2^{n−n^δ}; TM2 translation with per-step overhead
R^a (a = overhead exponent in `tm2Steps ≤ opSteps^{a+1}` form,
§24 field) gives log₂(total) ≈ (a+1)(n−n^δ): a=0 ⇒ fits
n−n^{δ′}; a=1 ⇒ ≈2n (exceeds brute force 2^n — shape broken,
computed at n=10⁶: 1.998·10⁶ vs budget 10⁶−10^{1.5}…);
a=2 ⇒ ≈3n. Poly(log)-additive overhead (per-step poly in
*input length* n, not in runtime) gives log₂(total) =
(n−n^δ)+O(log n): fits with δ′<δ eventually. Verdict:
**shape preserved iff overhead exponent a=0**
(log-additive/poly-in-n overhead); any a ≥ 1 breaks the
exponent — exact term `(a+1)(n−n^δ)` vs budget `n−n^{δ′}`.
Named field: `MissingLemma_TM2OverheadHyp.bound`
(`tm2Steps t ≤ t^{a+1}+t`); the a=0 instance is the
shape-preserving case, unproved for the Mathlib
PartrecToTM2 compilation at this grade (statement
:3790 carries no step bound). At poly grade no issue
(banked §32 composition). Disposition: **M8 test executed:
poly-grade PASS (banked), exponential-grade conditional on
a=0 overhead field.**

## DOPPLER

Cluster: M7/M8 terms. N_before 2 (Route A finite coherence;
TM2 overhead exponent); N_after 2 (k(N)/code-size tradeoff
term; overhead-exponent-a term) — contents sharpened to
exact forms, count unchanged; net 0; zoom +1 (finite vs
uniform); error_named yes (k(N)=⌈N/log₂(N+2)⌉ brute-force
table; (a+1)(n−n^δ) breaking term). ETA undefined.

## STOP

M7: finite coherence PASS non-uniformly (table code k=3,
size 2^{Θ(N)}; exhaustive code k(N)=Θ(N/log N) exact values);
uniform inhabitation = M7 open. M8: poly shape preserved by
banked §32 composition; exponential shape preserved iff
overhead exponent a=0 (`MissingLemma_TM2OverheadHyp`),
any a≥1 breaks exponent by factor (a+1). No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §24 append (attempt 3; attempt 1: botched
  placeholder projection statement, attempt 2: unqualified
  SlotIIAtom names Clocked/OEvalnQ/OCode — all fixed in-file,
  final build clean). Warnings linter-only.
- Axioms: all `#print axioms` (116 incl. two new §24 prints)
  subsets of trio or none (`tm2Overhead_conditional` propext
  only); `sorryAx` none in final build; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start/finish-check: dial_17 `8d980b0e`; our files only.
- Sources read verbatim this room: SettlementShadow.lean:50-57
  (RouteAObject), :131-134 (TM2TranslationHyp), SlotIIAtom
  §32 (:4241-4289), tm2_execute_translateCodeExt (:3784-3795).
- Numerics: minimal brute-force k(N) table (exact ceil
  values), table-code fuel accounting, overhead-exponent
  arithmetic at n=10⁶ — scratch python in temp, recomputed.
