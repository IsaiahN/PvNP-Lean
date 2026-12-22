# WATSON loop sqbound_36 - squared clocks (PHASE 2 fill-in, ZOOM regime-wise zeroPoint stratum): comp-outer composed-coordinate pullback in doubly-interior regime + prec rounds for SuccLayerK inners + conditional uniform comp-outer bound under regime preservation hreg; discharging hreg OPEN (exact term)

PHASE 2 FORTIFY fill-in (post-verdict; NO verdict claim —
verdict settled elsewhere). DIAL-OR-ZOOM DECISION: ZOOM
regime-wise zeroPoint stratum (continued sq34/35). Base
HEAD f4f1a55a (sq35 pushed); sqbound_36 lean commits
5b001238 (S1), 58231bf7 (S2), 756a6ec1 (S3).

QUESTION: (1) Outer regime pullback: comp cg f with cg
SuccLayerK — zero conditions pulled through cg's regime
form composed with f's hitting. (2) Succ-layer prec
rounds. (3) Assembly to general straight H + remaining
cases verbatim. Resonant residue: synthesis_verdict_02
classification residuals.

DOMAIN CENSUS (per object, never averaged):
- D1 shifted pullback + composed form (kernel):
  `shiftCoords k pref p` (Option list; none =
  unsatisfiable terminal current+k=0, k>=1; true
  accumulates shift, false unshifts via appended path),
  `pathVal_add_iff_shiftCoords` (interior iff under
  per-prefix interior inequalities),
  `compOuterCoords coreCg coreF k` (composed coords;
  none encoded by [] path), lengths
  <= coordDepth coreCg + coordDepth coreF
  (`compOuterCoords_length_le` via shiftCoords_length
  + pullZ_length_le). `eVal_comp_outer_A`: in
  doubly-interior regime (a+k1<t and composed interior
  inequalities at w = eVal coreF (pair (a+k1) t)),
  comp cg f vanishing at pair a t iff all composed
  coordinates vanish at pair (a+k1) t. Class precisely:
  cg SuccLayerK o, f SuccLayerK i (any depths; succ in
  outer position over stripped plain core coreCg).
- D2 prec rounds SuccLayerK (kernel): `pullZ_eq`
  (equality pullback), `not_mem_pullZ_nil`,
  `not_mem_zeroCoords_nil`,
  `eVal_eq_of_zeroCoords_agree` (plain values agreeing
  on zeroCoords are equal), and
  `precRoundVal_layerK_eq`: round values depend on seed
  a only through true-side values at a+k, under
  per-round interior regimes. Assembly: with sq18
  prec_rounds_eval_straight evals, prec values for
  SuccLayerK cg transfer across seeds agreeing on
  true-side-at-(a+k); a uniform prec pair hit bound
  needs per-round regime preservation (D3 term).
- D3 conditional comp-outer bound (kernel):
  `pair_hit_bound_compOuter_A`: comp-outer pairs
  (SuccLayerK outers/inners), given hit, IF regime
  preservation hreg holds (for all large t, composed
  interior inequalities at intermediate values
  eVal (strip i_i f_i) (pair (a+i_i) t)), THEN hit
  t' <= (max m (a+I+1)+2)^(2^D), I=max inner succ
  depth, D=max coordDepth of comp codes — explicit in
  (a,m,codeDepth,succDepth), no t0. Regime A
  construction via zeroPoint on composed false-
  projections; else given hit within a+I. hreg is NOT
  discharged: zeroPoint lower bounds do not control
  regimes of intermediate values (their coordinates are
  pullback expressions in (a,t') coordinates, with
  inequalities between them not forced by vanishing
  prescriptions). Exact remaining term.
- D4 remaining cases verbatim: (i) discharge hreg —
  regime control on intermediate values eVal f_i(...)
  under zeroPoint prescriptions (needs preservation
  theorems for specific f_i shapes or a two-sided
  zeroPoint with regime side-conditions built in);
  (ii) prec uniform pair bound (per-round hreg analog);
  (iii) succ under rfind'-headed codes (outside
  straightB entirely; rfind' assembly banked sq18 needs
  pair bound as input — now available for
  plain/layer/layerK and conditional comp-outer).
  Phi uniform stands for: plain (sq33), layer (sq34),
  SuccLayerK pairs (sq35), comp-outer conditional (D3).
- D5 verdict path (CLASSIFICATION scope; no verdict
  claim): clock units fuel k^2 both sq clocks; GAP
  actuals banked straight/depth1/cf4/L<=3; D1-D3 are
  hit-index bound-forms (tmCost via sq21 guards), no
  attainments >= gadget, no D0. General UNKNOWN both
  clocks at D4 cases.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-35. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` Phase 2 item 2 (assigned).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  SuccLayerK/stripSucc (sqbound_35), four-regime succ
  (sqbound_34), zeroCoords/zeroPoint/pullZ (sqbound_33),
  prec rounds (sqbound_18/31), split/ess (sq27-32).
- `papers/loop_sqbound_35.md` (banked prior record, via
  sq35 header/inventory and D4 comp-outer term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5,
no P=NP verdict claim):
- `H(pair)`: SuccLayerK pairs unconditional (sq35);
  comp-outer pairs conditional on hreg (D3). General
  straight unconditional: OPEN (D4(i)).
- `H(comp)`: inner SuccLayerK via D2 forms; outer
  SuccLayerK conditional iff (D1/D3); discharge OPEN.
- `H(prec)`: rounds agreement for SuccLayerK cg (D2);
  uniform prec pair bound OPEN (D4(ii)).
- `H(rfind')`: banked assembly (sq18/21/30) fed by the
  unconditional pair bounds above.
- Phi vs gadget: GAP actuals banked; bound-forms only
  new; general UNKNOWN both clocks. No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(all builds via global build-slot wrapper, owner
sqbound-shadow, serialized). #Axiom audit: standard trio
for all sqbound_36 additions (pathVal_add_iff_shiftCoords,
eVal_comp_outer_A, compOuterCoords_length_le, pullZ_eq,
eVal_eq_of_zeroCoords_agree, precRoundVal_layerK_eq,
pair_hit_bound_compOuter_A); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: shiftCoords recursion on p with
prefix-interior iff by induction (kernel D1); composed
iff via pullZ_correct composition (kernel D1); equality
pullback by induction on plain codes (kernel D2); prec
round agreement by round induction (kernel D2);
conditional comp-outer bound by maximal-shift case split
(kernel D3); regime-preservation discharge (analysis
D3/D4: obstruction named — intermediate-value regimes
not controlled by vanishing prescriptions).
Not searched: hreg discharge (D4(i) term), prec uniform
bound (D4(ii)), succ under rfind' (D4(iii)), native
K=64 routes.
