# WATSON loop sqbound_32 - squared clocks (ZOOM prescription-existence stratum): least consistent prescription existence by well-ordering (descent termination) + Phi_pair <= tower(len*t0) from given hit + cf4 unconditional-in-m least bound (31*V+2)^16; uniform (a,m,code) bound on least measure OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM prescription-existence
stratum (continued sqbound_31; tether map D3). This loop
formalises block descent as well-ordering over consistent
prescriptions: a least-measure solution of both zeroEq
systems (rebuilt-index form) exists whenever a simultaneous
hit is given, and composing with the buildCoord tower gives
an explicit Phi_pair bound in (code, given-hit). Bounding
the least measure uniformly in (a,m,code) remains OPEN —
named exactly below; no filler claim.

QUESTION: (1) Existence of consistent phi <= B(a,m,code)
meeting both zeroEq systems on false-side essentials,
lexicographic descent by depth. (2) Unconditional
Phi_pair <= tower(B) composed, then comp/prec assembly.
(3) Verdict in clock units (fuel k^2, both sq clocks).
Base HEAD f88cc3bb (sqbound_31 pushed); sqbound_32 lean
commits b6bd87a8 (S1), 7ef6fa8e (S2), S3 below.

DOMAIN CENSUS (per object, never averaged):
- D1 least prescription existence (kernel): actor
  arbitrary cf1 cf2, fixed a m, given simultaneous hit
  t0 >= m. Currency `presAdm` (consistent depth-D phi,
  phi [] >= m, both eVal zero at rebuilt index
  buildCoord D phi), `presMeasure D phi` (sum over
  pathsLE D), `exists_least_presAdm`: the assignment
  pathVal . t0 is admissible (rebuilt index = t0 by
  buildCoord_spec at []), the admissible set is nonempty,
  and Nat.find gives a least-measure admissible phi*.
  Coordinate bounds: phi* p <= presMeasure phi*
  (`le_presMeasure_of_mem`); measure of the hit assignment
  <= (pathsLE D).length * t0 (`presMeasure_le_of_point`,
  pathVal_le). Descent terminates at a least solution —
  block descent over essential coordinates formalised.
- D2 Phi_pair form (kernel): `pair_hit_least_prescription`:
  with D = max coordDepth + 1, the least prescription
  rebuilds to a simultaneous hit t' >= m with
  t' <= (B*+2)^(2^D), B* = presMeasure phi*
  <= (pathsLE D).length * t0; explicitly
  Phi_pair(cf1,cf2,a,m) <= ((pathsLE D).length*t0+2)^(2^D)
  whenever a hit t0 >= m exists. Disjoint systems: no t0,
  no admissible prescription — none/min-form complementary
  (sq21/30 banked). Comp/prec assembly from the least
  prescription reuses sq31 pullbacks (inner value/round
  agreement); no new comp/prec claim beyond sq31.
- D3 cf4 instance (kernel): `cf4_hit_least_bound`:
  coordDepth cf4 = 3 (D=4, (pathsLE 4).length = 31 by
  decide), given hit V <= (sqrt (sqrt m)+1)^4 explicit in
  m, hence t' <= (31*((sqrt (sqrt m)+1)^4)+2)^16 —
  unconditional in m (hit-index bound-form; weaker than
  sharp sq30 Phi, validates the least-prescription route
  end-to-end). sq26 singleton: D4-route applies with its
  singleton ess set (sq31 fresh instance); no separate
  least bound claimed.
- D4 open term (exact): bound B* (least admissible
  measure) — equivalently some simultaneous hit's
  false-side essential values — uniformly in (a,m,code).
  D2 gives B* <= (pathsLE D).length * t0 for the GIVEN
  hit; Lexicographic least-assignment solving of the
  zeroEq systems with values bounded a priori in
  (a,m,code) is not proved. Phi_pair unconditional in
  (a,m,code) stands only: pure-head m/Phi1(m) (sq29),
  disjoint none (sq30), cf4 (sqrt(sqrt m)+1)^4 (sq30)
  and its least-form (31*V+2)^16 (D3).
- D5 verdict in clock units (CLASSIFICATION VERDICT
  scope; fuel k^2, k=M+2, both sq clocks): straight
  GAP-PERSISTS ∀k (banked actual tmCost < gadget);
  depth1 GAP ∀k>=9 (banked); cf4 GAP ∀k>=4096 (banked
  actuals; D3 bound-form feeds the same hit range);
  L<=3 GAP by no-hit (banked); tower bound-form crossing
  D>=2 stands bound-form only — D2/D3 are hit-index
  bounds, NOT tmCost attainments >= gadget; no crossing
  attainment found, no D0 named. General UNKNOWN both
  clocks; exact term D4.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-31. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (assigned section, done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  fresh prescription + split (sqbound_30/31), buildCoord
  API (sqbound_20), pathsLE/ess sets (sqbound_27),
  zeroEq (sqbound_20), cf4 fourth-power (sqbound_06/30).
- `papers/loop_sqbound_31.md` (banked prior record, via
  sqbound_31 header/inventory and D4 term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: least-prescription existence + Phi_pair
  <= tower(len*t0) conditional on given hit (D1/D2, new);
  unconditional explicit only pure-head/disjoint/cf4.
  General (a,m,code)-uniform Phi_pair: OPEN (D4).
- `H(comp)`: sq31 fresh pullback stands; least-form via
  D2 inner agreement; general OPEN (D4 term for inner).
- `H(prec)`: sq29/31 round agreements stand; general OPEN.
- `H(rfind')`: banked triangular/min-form (sq18/21/30).
- Phi vs gadget: GAP-PERSISTS straight/depth1/cf4/L<=3
  (actuals banked); bound-form tower crossing only, no
  attainments; general UNKNOWN both clocks. No D0.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(final build routed through the global build-slot wrapper
`lean-build-slot.ps1`, owner sqbound-shadow, serialized;
disclosed build incidents this loop: one background build
cancelled by server restart (0xC0000409-era overload
period) and rebuilt via wrapper; one wrapper EXIT=1 traced
to PowerShell native-stderr handling of the lake
FormalPapers warning with zero lean error sites and full
axiom prints, resolved with Continue error preference —
final EXIT=0; wrapper-session relative log redirects did
not materialize in the tree on two runs, BUILD-END EXIT
used as evidence). #Axiom audit: standard trio for all
sqbound_32 additions (exists_least_presAdm,
presMeasure_le_of_point, pair_hit_least_prescription,
cf4_hit_least_bound); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: well-ordering least-prescription via
Nat.find over admissible assignments (kernel D1);
measure/coordinate bound lemmas by list induction
(kernel D1); tower composition (kernel D2); cf4 D=4/31
decide computations + pow monotonicity (kernel D3);
uniform (a,m,code) bound on least measure (analysis D4:
open; given-hit bound only).
Not searched: a priori solving of zeroEq systems with
values in (a,m,code) (D4 term), general maximal depB2
coord bound, []-essential fresh prescription (rigidity),
non-straight cg prec values, native K=64 routes.
