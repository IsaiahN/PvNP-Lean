# WATSON loop sqbound_35 - squared clocks (PHASE 2 fill-in, ZOOM regime-wise zeroPoint stratum): iterated succ layers SuccLayerK with stripped plain core + uniform Phi_pair (max m (a+K+1)+2)^(2^D) for SuccLayerK pairs; succ in comp-outer position OPEN (exact term)

PHASE 2 FORTIFY fill-in (post-verdict; verdict already
settled elsewhere per synthesis_verdict_02 — this record
makes NO verdict claim). DIAL-OR-ZOOM DECISION: ZOOM
regime-wise zeroPoint stratum (continued sq34). Base HEAD
b87bb7e9 (sq34 pushed, pre-bump pins; file builds at
current pins via wrapper); sqbound_35 lean commits
1c67532f (S1), ab08b7fe (S2), 44e6cd3d (S3).

QUESTION: (1) Iterated-shift normal form for succ^2+
and succ under pair components. (2) Unconditional
Phi_pair for the extended class. (3) comp/prec assembly
status + clock-unit verdict path (bound-form). Resonant
residue: synthesis_verdict_02 classification residuals
(A1 succ>=2 named there).

DOMAIN CENSUS (per object, never averaged):
- D1 extended class (kernel): `SuccLayerK k cf` (plain,
  or comp f succ with SuccLayerK (k-1) f — succ layers
  stripped from comp-inner position; succ under pair
  components admitted since pair components are
  arbitrary SuccLayerK codes in applications below).
  `stripSucc k cf` lands on plain core
  (`SuccLayerK_plain_core`); plain codes untouched
  (`stripSucc_plain`); evaluation shifts:
  `eVal cf z = eVal (stripSucc k cf) (z+k)`
  (`eVal_stripSucc`); depth nonincrease
  (`coordDepth_stripSucc_le`, succ adjustment 0).
  Interior: a+k<t -> pair a t + k = pair (a+k) t
  (`pair_add_interior`). Coordinates layerCoordsK =
  zeroCoords of core, lengths <= coordDepth cf.
- D2 regime-A form (kernel): `eVal_layerK_A` /
  `layerK_facts_A` at shifted point pair (a+k) t:
  single true-side hypothesis at a+k (core plain),
  [] excluded in regime, false-side at t. This is
  sq34's layer lemma with 1 replaced by stripped
  depth k throughout (sq34 recovered at k=1 up to the
  conditional-side formulation, which this unifies).
- D3 uniform Phi_pair extended class (kernel):
  `pair_hit_bound_layerK`: SuccLayerK k1 cf1,
  SuccLayerK k2 cf2 (any succ depths), given hit ->
  simultaneous hit t' <= (max m (a+K+1)+2)^(2^D),
  K=max k1 k2, D=max coordDepth — explicit in
  (a,m,codeDepth,succDepth), no t0. Case split:
  a+K<t0 (regime A via zeroPoint at lower bound
  max m (a+K+1); zero-forcing against t0) else
  t0<=a+K take t'=t0 bounded in a. Corollary
  `hitBound2_pair_layerK`. Recovery: k=0 plain (sq33
  sharper a-free bound also stands), k=1 sq34 layer
  bound shape (sq34's (max m (a+2)+2) vs here
  (max m (a+K+1)+2) at K=1: same form, sq35 bound
  marginally weaker by the +1 regime margin; both
  stand). Comp/prec assembly: sq31 pullbacks compose
  with D2 forms for plain/layerK inners; prec rounds
  with succ-layer cg need regime treatment per round
  (D4).
- D4 open term (exact): succ in comp-outer position
  over non-plain cores: comp cf g with cf SuccLayerK
  and g SuccLayerK/plain mixed beyond top layer —
  regime conditions of cf must be pulled back through
  g (shifted points of shifted points in outer
  coordinates; regime assignment on eVal g (pair a t)
  coords, not on (a,t) directly). Also prec cg with
  succ rounds (round inputs shift each round).
  Phi uniform stands for: plain (sq33), one-succ-layer
  (sq34), SuccLayerK pairs (D3), pure-head (sq29),
  disjoint (sq30), cf4 (sq30).
- D5 verdict path (CLASSIFICATION scope; NO verdict
  claim this loop — verdict settled elsewhere): clock
  units fuel k^2 both sq clocks; GAP-PERSISTS actuals
  banked straight/depth1/cf4/L<=3; D3 Phi is hit-index
  bound-form (tmCost via sq21 guards), not saturation;
  no D0 claim. General UNKNOWN both clocks at D4 class.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-34. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` Phase 2 order item 2 (assigned).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  four-regime succ analysis (sqbound_34), zeroCoords/
  zeroPoint (sqbound_33), split/ess/fresh (sq27-32).
- `papers/loop_sqbound_34.md` (banked prior record, via
  sq34 header/inventory and D4 succ-depth term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5,
no P=NP verdict claim):
- `H(pair)`: SuccLayerK pairs UNCONDITIONAL Phi =
  (max m (a+K+1)+2)^(2^D) (D3, new); plain sq33 sharper;
  layer sq34 stands. General straight: OPEN (D4).
- `H(comp)`: plain/layerK inner via D2 forms + sq31
  pullbacks; comp-outer SuccLayerK OPEN (D4).
- `H(prec)`: banked (sq18/29/31); succ-layer cg rounds
  OPEN (D4).
- `H(rfind')`: banked triangular/min-form (sq18/21/30);
  D3 Phi feeds sq21 guard form (bound-form).
- Phi vs gadget: GAP actuals banked; bound-form only
  new; general UNKNOWN both clocks. No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(all builds via global build-slot wrapper, owner
sqbound-shadow, serialized). #Axiom audit: standard trio
for all sqbound_35 additions (eVal_stripSucc,
pair_add_interior, layerCoordsK_length_le, eVal_layerK_A,
layerK_facts_A, pair_hit_bound_layerK,
hitBound2_pair_layerK); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: SuccLayerK/stripSucc recursion with
shift evaluation by induction on k (kernel D1);
pair_add_interior by induction via unpair_succ_fst_lt
(kernel D1); regime-A form both directions at shifted
point pair(a+k)t (kernel D2); uniform bound by maximal-
shift case split (kernel D3).
Not searched: comp-outer SuccLayerK pullback (D4 term),
prec succ rounds, native K=64 routes.
