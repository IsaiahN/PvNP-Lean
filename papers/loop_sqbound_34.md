# WATSON loop sqbound_34 - squared clocks (ZOOM regime-wise zeroPoint stratum): succ boundary regime normal form + layer-code regime-A form + uniform Phi_pair (max m (a+2)+2)^(2^D) for plain-or-one-succ-layer pairs in all four regimes; succ depth>=2 OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM regime-wise zeroPoint stratum
(continued sqbound_33). Priority update (2026-12-22,
recorded): P-vs-NP verdict is the sole critical path;
this room finishes sqbound_34 to its done-when, then
STOPS — no sq35 loop until main session signals. Build
slot priority goes to P-critical rooms; this loop used
the wrapper without tight retry loops.

QUESTION: (1) Regime normal form for succ-containing
straight codes (four sq20 regimes). (2) Regime-wise
zeroPoints + unconditional Phi_pair for all straight
pairs. (3) Verdict in clock units. Base HEAD 0d75b449
(sqbound_33 pushed); sqbound_34 lean commits ea58e32c
(S1), ec9483cf (S2), f84bc190 (S3).

DOMAIN CENSUS (per object, never averaged):
- D1 regime characterization (kernel): `pair_succ_cases`
  (four disjoint regimes of pair a t + 1: a+1<t ->
  pair(a+1)t; a+1=t -> pair t 0; t<a -> pair a(t+1);
  a=t -> pair 0(a+1), from unpair_succ_*),
  `pathVal_pair_succ_cases` (shifted coordinate vanishing
  = four-regime conjunction), `eVal_comp_succ_plain_cases`
  (plain f: comp f succ zero iff four regime
  implications over zeroCoords f at shifted points).
- D2 layer regime-A form (kernel): LayerPlain cf =
  plainB cf OR cf = comp f succ with plain f.
  layerCoords = zeroCoords cf (plain) resp. zeroCoords f
  (succ layer); lengths <= coordDepth cf, succ depth
  adjustment 0 (`layerCoords_length_le`).
  `eVal_layer_A` / `layer_facts_A`: in regime a+1<t,
  vanishing iff true-side conditions (at a resp. a+1,
  conditional hypotheses so each case reads only its
  side), no [] condition (dischargeable from a hit:
  [] forces pair=0, contradicting the regime), false-
  side conditions at t.
- D3 uniform Phi_pair layer pairs (kernel):
  `pair_hit_bound_layer`: LayerPlain cf1 cf2, given hit
  t0>=m, simultaneous hit t' with
  t' <= (max m (a+2)+2)^(2^D), D = max coordDepth —
  explicit in (a,m,codeDepth), no t0 dependence.
  Regime A: t' = zeroPoint D F (max m (a+2)) (lower bound
  forces regime; zero-forcing against t0 discharges the
  =0 case). Regimes B/C/D: t' = t0, bounded by a+1
  (a+1 <= base <= base^(2^D)). Corollary
  `hitBound2_pair_layer`: Phi(a,m) =
  (max m (a+2)+2)^(2^D). Consistency: plain pairs also
  satisfy this, but sq33 bound (m+2)^(2^D) is sharper
  (a-independent); both stand. Comp/prec assembly: sq31
  pullbacks compose (plain/layer inners via D2 form);
  general H OPEN at D4.
- D4 open term (exact): succ depth >= 2 (nested succ
  layers: regime conditions iterate shifts — shifted
  coordinates of shifted coordinates, regime splits on
  coords of coords) and succ under pair components in
  mixed positions (regime assignment per component
  independently, simultaneous regime zeroPoints). Phi
  uniform stands for: plain (sq33), layer (D3),
  pure-head (sq29), disjoint (sq30), cf4 (sq30).
- D5 verdict in clock units (CLASSIFICATION VERDICT
  scope; fuel k^2, k=M+2, both sq clocks): straight
  GAP-PERSISTS ∀k (banked actuals); depth1 GAP ∀k>=9
  (banked; depth1 succ codes are layer codes when the
  succ is comp-inner — D3 bound-form applies, actuals
  remain the banked ones); cf4 GAP ∀k>=4096 (banked);
  L<=3 GAP by no-hit (banked); tower bound-form crossing
  D>=2 bound-form only; D3 Phi is hit-index bound-form
  (tmCost via sq21 guards), NOT saturation: no
  attainment >= gadget at any depth, no D0 named.
  General (succ-depth>=2) UNKNOWN both clocks; D4 term.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-33. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (assigned section, done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  unpair_succ_* + zeroEq succ cases (sqbound_09/20),
  zeroCoords/zeroPoint (sqbound_33), split/ess/fresh
  machinery (sqbound_27-32), cf4 (sqbound_06/30).
- `papers/loop_sqbound_33.md` (banked prior record, via
  sqbound_33 header/inventory and D4 succ term).
- Priority update 2026-12-22 (session instruction,
  recorded above): finish sq34, then stop.
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: layer pairs UNCONDITIONAL Phi =
  (max m (a+2)+2)^(2^D) (D3, new); plain sharper sq33;
  pure-head/disjoint/cf4 banked. General straight
  (succ depth>=2 / succ under pair): OPEN (D4).
- `H(comp)`: layer inner via D2/D3 + sq31 pullback;
  succ-depth>=2 inner OPEN (D4).
- `H(prec)`: banked straight rounds + ess agreements
  (sq18/29/31); general OPEN.
- `H(rfind')`: banked triangular/min-form (sq18/21/30);
  layer Phi feeds sq21 guard form (bound-form).
- Phi vs gadget: GAP-PERSISTS straight/depth1/cf4/L<=3
  (actuals banked); bound-form crossings only, no
  attainments; general UNKNOWN both clocks. No D0.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(all builds via global build-slot wrapper, owner
sqbound-shadow, serialized single attempts without retry
loops per priority update; one transient git index.lock
from a sister process cleared without intervention).
#Axiom audit: standard trio for all sqbound_34 additions
(pair_succ_cases, pathVal_pair_succ_cases,
eVal_comp_succ_plain_cases, eVal_layer_A, layer_facts_A,
pair_hit_bound_layer, hitBound2_pair_layer);
Lean.ofReduceBool only via sq1K64_table. Design/shadow
only: no filler existence claimed, no P=NP or P!=NP claim,
no circuit lower bound. Docs and ledger not updated;
sister files untouched.

Closures searched: four-regime shifted characterization
by trichotomy + unpair_succ_* (kernel D1); layer regime-A
form both directions by LayerPlain cases (kernel D2);
regime-wise uniform bound (A construction, B/C/D given
hit) (kernel D3); nested-succ regime iteration
(analysis D4: named, not formalized).
Not searched: succ depth>=2 normal form (D4 term), succ
under pair mixed regimes, prec/rfind' plain analogues,
native K=64 routes. STOP after this loop per priority
update; no sq35 until main signals.
