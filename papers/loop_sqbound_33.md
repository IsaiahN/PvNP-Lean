# WATSON loop sqbound_33 - squared clocks (ZOOM measure stratum): zero-coordinate normal form for plain codes + uniform Phi_pair (m+2)^(2^D) in (m,codeDepth) by zeroPoint construction; succ extension OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM measure stratum (continued
sqbound_32; bounding step structural, tower exponents not
re-dialled). This loop proves the uniform measure bound
for succ-free straight (plain) pairs: zero conditions are
coordinate-vanishing conditions, false-side ones are met
by an explicit depth-D construction bounded in (m,D)
alone. General straight pairs with succ remain OPEN
(exact term D4: succ-shifted coordinates).

QUESTION: (1) Uniform bound on least admissible measure
in (a,m,code) without t0. (2) Unconditional Phi_pair
composed, comp/prec assembly to general H. (3) Verdict
in clock units (fuel k^2 both sq clocks). Base HEAD
71c8a798 (sqbound_32 pushed); sqbound_33 lean commits
22b0045a (S1), 9bf544ea (S2), S3 below.

DOMAIN CENSUS (per object, never averaged):
- D1 zero-coordinate normal form (kernel): actor plain
  cf (plainB: no succ/prec/rfind'). Currency pullZ
  pullback (pathVal p (eVal g z)=0 iff input coords in
  pullZ g p vanish; left/right prepend head, pair splits
  by head ([] conjoins), comp composes, zero/query
  vacuous since eVal=0) `pullZ_correct`, and
  `zeroCoords cf` with `eVal_eq_zero_iff_zeroCoords`:
  eVal cf z = 0 iff all zeroCoords vanish at z. Lengths
  <= coordDepth (`pullZ_length_le`,
  `zeroCoords_length_le`).
- D2 uniform construction (kernel): `zeroPoint D F m`:
  pathVals on F (length<=D) vanish (`zeroPoint_spec`),
  size <= (m+2)^(2^D)-1 (`zeroPoint_bound`), and either
  >= m or = 0 (`zeroPoint_ge_or_zero`); if = 0 then any
  F-satisfying index is 0 or m=0
  (`zeroPoint_zero_forces`).
- D3 unconditional Phi_pair for plain pairs (kernel):
  `pair_hit_bound_plain`: plain cf1 cf2, given hit
  t0>=m, exists simultaneous hit t' with
  m <= t' <= (m+2)^(2^(max coordDepth)) — explicit in
  (m, codeDepth), NO t0, NO a dependence. Proof: S1
  conditions at pair a t0; true-side a-fixed; [] in Z
  forces a=t0=m=0 (t'=0 subcase); else false-side via
  zeroPoint (lower bound via D2 forcing against t0).
  Corollary `hitBound2_pair_plain`:
  Phi(a,m) = (m+2)^(2^D) unconditional HitBound2 for
  plain pairs (whenever a hit exists above m — the
  HitBound2 form; disjoint pairs have no hit and fall
  in the none/min-form). Instance plainB_cf4 by decide
  (bound weaker than sharp sq30 (sqrt(sqrt m)+1)^4;
  validation). Comp/prec: sq31 pullbacks compose with
  D3 for plain inners (inner plain => zeroCoords form
  available); general succ inner OPEN (D4).
- D4 open term (exact): succ-containing straight codes.
  pathVal p (z+1) is not a projection of z (sq20
  unpair_succ_* boundary splits: interior/midpoint/
  second/diagonal cases give shifted projections with
  carries); a zero-coordinate normal form with succ
  needs case-split conditions (four boundary regimes)
  and a uniform bound over regime-specific zeroPoints.
  Also: prec/rfind' components (excluded from straight
  entirely). Phi_pair uniform stands for: plain pairs
  (D3), pure-head ess (sq29), disjoint (sq30), cf4
  sharp (sq30). Least-measure bound of sq32 is now
  discharged for plain pairs via D3 (B* <= measure of
  pathVal . t' hit assignment <= len * (m+2)^(2^D)).
- D5 verdict in clock units (CLASSIFICATION VERDICT
  scope; fuel k^2, k=M+2, both sq clocks): straight
  GAP-PERSISTS ∀k (banked actual tmCost < gadget);
  depth1 GAP ∀k>=9 (banked; depth1 codes with succ are
  NOT plain — their GAP is banked actuals, not D3);
  cf4 GAP ∀k>=4096 (banked actuals; D3 bound-form
  (m+2)^8 at D=3 is weaker, no attainment claim);
  L<=3 GAP by no-hit (banked); tower bound-form crossing
  D>=2 stands bound-form only; D3 Phi is a hit-index
  bound (tmCost via banked sq21 guards), NOT saturation:
  no attainment >= gadget at any depth, no D0 named.
  General (succ-inclusive) UNKNOWN both clocks; D4 term.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-32. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (assigned section, done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  eVal/zeroEq/pathVal definitions and succ splits
  (sqbound_09/20), fresh/split/ess machinery
  (sqbound_27-32), buildCoord tower (sqbound_20),
  cf4 (sqbound_06/30).
- `papers/loop_sqbound_32.md` (banked prior record, via
  sqbound_32 header/inventory and D4 measure term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5):
- `H(pair)`: plain pairs UNCONDITIONAL Phi =
  (m+2)^(2^D) (D3, new); pure-head/disjoint/cf4 banked;
  succ-containing straight pairs OPEN (D4).
- `H(comp)`: plain inner via D3 zeroCoords + sq31
  pullback; succ inner OPEN (D4); true-head ess inner
  Phi=m banked (sq29).
- `H(prec)`: straight rounds banked (sq18); ess round
  agreements banked (sq29/31); general OPEN.
- `H(rfind')`: banked triangular/min-form (sq18/21/30);
  plain-pair Phi feeds sq21 guard form (bound-form).
- Phi vs gadget: GAP-PERSISTS straight/depth1/cf4/L<=3
  (actuals banked); plain Phi bound-form only, no
  attainments; general UNKNOWN both clocks. No D0.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(all builds via global build-slot wrapper, owner
sqbound-shadow, serialized; sq32-disclosed restart/PS-
stderr incidents not repeated — wrapper EXITs clean).
#Axiom audit: standard trio for all sqbound_33 additions
(pullZ_correct, eVal_eq_zero_iff_zeroCoords,
zeroPoint_spec, zeroPoint_bound, pair_hit_bound_plain,
hitBound2_pair_plain); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: pullZ/zeroCoords normal form by
induction with head-split cases (kernel D1); zeroPoint
construction + spec/bound/lower-bound by depth induction
(kernel D2); uniform Phi composition with []-subcase and
forcing discharge (kernel D3); succ generalization
(analysis D4: shifted-coordinate regime splits named, not
formalized).
Not searched: succ-containing uniform bound (D4 term),
prec/rfind' plain analogues, general maximal depB2 coord
bound, native K=64 routes.
