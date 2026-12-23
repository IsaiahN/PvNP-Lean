# WATSON loop sqbound_40 - squared clocks (PHASE 2 fill-in, ZOOM regime-wise zeroPoint stratum): hhitint NOT dischargeable in general (boundary-only hits family, kernel) + weakened ineq_at' (hsnd0/hsnd2 only) + conditional bound under weakened hV' + instance discharge by computation; two-sided hit interiority OPEN (exact term)

PHASE 2 FORTIFY fill-in (post-verdict; NO verdict claim).
CORRECTION NOTE (2026-12-22): literal P=NP settlement is
the critical path; the v4 asserted theorem is a milestone,
not the endpoint. This room finishes sq40 to its
done-when, then STOPs — no sq41 until main signals
settlement-route relevance. Slot priority to the
settlement census room (records, minimal builds).
DIAL-OR-ZOOM DECISION: ZOOM regime-wise zeroPoint stratum
(continued sq34-39). Base HEAD 00054167 (sq39 pushed);
sqbound_40 lean commits 879447bf (S1), bbf717d4 (S2), S3 below.

QUESTION: (1) hhitint: some doubly-interior hit with
explicit bound, or boundary-only family. (2) hV finite
discharge. (3) Prec per-round analog.

DOMAIN CENSUS (per object, never averaged):
- D1 hhitint disposition (kernel): REFUTED in general.
  `compOuter_boundary_only_hits`: outer
  comp (comp left succ), inner right, a=0: every hit
  satisfies ¬(fst w + 1 < snd w) at u=[] (all hits are
  boundary/diagonal regime), while diagonal hits
  pair x x exist for all x (unbounded boundary hits).
  So no doubly-interior hit exists for this family at
  any bound, and route (a) transformation via two-sided
  construction at lo from t0-values cannot produce
  interior hits for this family either (none exist to
  transform to; sq39 S2's repaired instance is a
  different family, comp right-right succ / right,
  where interior hits do exist). Least-prescription
  (sq32) bound for the boundary family: least hit is
  t=0, but its measure form is t0-dependent in general.
  `twoSidedPoint_ineq_at'`: queried inequality needs
  only hsnd0 ([false]-branch itself not in V) + hsnd2
  (no V-extension of [false,true] branch) — fst-
  grandchild forcing argument; full hsnd unnecessary.
  `prefixB` finite form: ∀sfx, x++sfx∉V iff
  ∀r∈V, prefixB x r=false (decidable finite check).
- D2 conditional bound weakened (kernel):
  `pair_hit_bound_compOuter_twoSided'` (S2): sq39 bound
  under weakened hV' (hsnd0/hsnd2 forms) via ineq_at'.
- D3 instance discharge (kernel): sq38 codes
  (comp (comp right right) succ / right, both pair
  components): hhitint by decide on unique zero-coord,
  hV' by finite computation (Vt=[[false,false]] by
  decide; hsnd0/hsnd2/hpre by simp/decide), conclusion
  hit within bndTS bound. Finite hV' checks are
  decidable per concrete family (prefixB form); general
  discharge from CoordialPrefix structure remains open
  (σ-tail vs composed-path prefixes alignment).
- D4 open term (exact): doubly-interior hit existence
  with explicit bound in (a,m,code) for o>=1 families
  beyond CoordialPrefix+finite-checkable ones —
  boundary-only families (D1) show interior hits need
  not exist; least-hit bounds for boundary regimes
  (regime-specific two-sided constructions B/C/D with
  equality prescriptions) are the remaining route.
  Prec per-round analog: same boundary-regime issue
  per round (round regimes depend on round values).
- D5 verdict path (CLASSIFICATION scope; no verdict
  claim): clock units fuel k^2 both sq clocks; GAP
  actuals banked straight/depth1/cf4/L<=3; D2/D3 are
  bound-forms/instance discharges, no attainments >=
  gadget, no D0. General UNKNOWN both clocks at D4.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-39. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` Phase 2 item 2 (assigned).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  twoSidedPoint (sqbound_39), shiftCoords/compOuterCoords
  (sqbound_36/37), SuccLayerK (sqbound_35), zeroPoint
  (sqbound_33), prec rounds (sqbound_36/38).
- `papers/loop_sqbound_39.md` (banked prior record, via
  sq39 header/inventory and D4 hhitint/hV term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5,
no P=NP verdict claim):
- `H(pair)`: comp-outer o>=1 conditional bound under
  weakened hV' (D2); instance discharged (D3);
  unconditional o>=1 OPEN (D4 boundary regimes).
- `H(comp)`: outer succ depth>=1 conditional iff (D2);
  discharge OPEN (D4).
- `H(prec)`: seed transfer (sq38); uniform prec pair
  bound OPEN (per-round boundary regimes, D4).
- `H(rfind')`: banked assembly (sq18) + succ first-hit
  (sq37).
- Phi vs gadget: GAP actuals banked; bound-forms only
  new; general UNKNOWN both clocks. No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(all builds via global build-slot wrapper, owner
sqbound-shadow, serialized). #Axiom audit: standard trio
for all sqbound_40 additions (twoSidedPoint_ineq_at',
forall_append_not_mem_iff_prefixB,
compOuter_boundary_only_hits,
pair_hit_bound_compOuter_twoSided',
compOuter_instance_bound); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: boundary-only hits by regime case
analysis on shifted fst (kernel D1); weakened ineq_at'
via fst-grandchild forcing (kernel D1); prefixB finite
form (kernel D1); conditional bound restated (kernel
D2); instance hhitint/hV' discharge by computation
(kernel D3); doubly-interior hit existence in general
(analysis D1/D4: refuted by boundary family).
Not searched: boundary-regime two-sided constructions
(D4 term), prec per-round boundary regimes, native
K=64 routes.
