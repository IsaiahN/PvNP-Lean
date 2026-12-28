# Loop frontierb3b_mint_144: tolerance-inflation gap (NEW ATOM), monotone-transfer REFUTED, named absence booked in `closure(Γ)` — PARTIAL

Scope: Tier B (SETTLEMENT / UNBUNDLE-OR-ABSENCE). MODE: grounded. The
single room question: does `closure(Γ)` admit a `Dfun89`-bounded exact
`ε/2` gate per canonical coin (`CanonicalPanel143`), or is that a
genuine absence in `closure(Γ)`? Two independent moves per [C]:
(1) UNBUNDLE a genuinely new atom/failing term explaining the `ε/2`
gap, not a relabel of `CanonicalPanel143` and not an 8th `Dfun89`
level; (2) IMPORT-OR-ABSENCE, where Mint140 already refuted the AW15
import. No P=NP/P!=NP claim.

## Before-room closure declaration ([D])

`closure(Γ)` = in-repo Lean files `FrontierB3bMint126` (canonical
cover `canonCover126`, bad `≤ ε/4`), `FrontierB3bMint139` (numeric
width REFUTED, `¬ WindowWidth139` at `(10,1/8)`),
`FrontierB3bMint140` (AW15 import REFUTED,
`RemainingField_Absence_AW15Construction`),
`FrontierB3bMint141` (seven-level `Dfun89` budget `dfunBound141`,
fixed sliderule, NOT to be widened), `FrontierB3bMint142`
(`CanonicalPanel142 ≡ Pointwise142`, named refusal
`PanelCoinMismatch142`), `FrontierB3bMint143` (`CoinMorphism143`,
tolerance bookkeeping `ε − ε/2 = ε/2 > 0`, named refusal
`CoinTransport143`, `CanonicalPanel143 ≡ BsetCover143 ≡ Pointwise143
≡ PerCoinGate143 ≡ RestrictedGate143`). Declared in-file as
`ClosureGamma144` and discharged as `closureGamma144` by application.
The universe is unclosed: `ExactHalfGateAbsence144` is booked relative
to `closure(Γ)` only; no absolute nonexistence outside it is claimed.

Fixed sliderule ([A], concrete rule 9): `Dfun89` numeral,
`dfunBound141`, and the window are fixed before the loop reads them;
every refusal is named, none is re-widened. Fractional coverage
`ε/8 + ε/4 + ε/8 = ε/2` (`panelFractionSum144`) is a Monty-Hall
search note only ([B]), never a proof obligation. The direct
panel-reconciliation route is ROOM-SPENT (mint_142, mint_143) and is
not re-opened.

## Verdict: PARTIAL — new atom, new refusal, named absence booking

`lean/FrontierB3bMint144.lean` (`FrontierB3bMint.Mint144`; imports
Mint143, Mint142, Mint141, Mint140, Mint139, Mint126; kernel
`EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings — 41
`#print axioms` items, all trio).

**Move 1 (UNBUNDLE) — NEW ATOM `ToleranceInflationGap144` (DISCHARGED).**

Mint143 read the tolerance gap only numerically (`ε − ε/2 = ε/2 > 0`).
That is named failure (ii), the anchor read too narrowly: the window
deviation `windowDev n ε = √10·√(ln(1/ε))/√n` is ANTI-MONOTONE in
`ε`, so halving `ε` strictly WIDENS the set of inputs `x` that one
`Dfun89`-bounded gate `P r j` must read correctly, at the SAME fixed
degree cap. Discharged in-file:

- `windowDev_sq144` / `windowDev_sq_half144`: exact squared inflation
  `windowDev n (ε/2)² − windowDev n ε² = 10·ln 2 / n > 0` for
  `0 < ε ≤ 1`, `0 < n`. The increment is independent of `ε`.
- `windowDev_lt_half144`: strict anti-monotonicity of the deviation.
- `windowGood_antiMono144`: strict inclusion of obligations
  `WindowGood112 n x ε r → WindowGood112 n x (ε/2) r`, hence
  `CanonicalPanel143 → EpsilonAnchor144`
  (`epsilonAnchor144_of_canonicalPanel143`): the ε/2 panel strictly
  dominates any tolerance-ε reading.
- `sampleBad_iff_windowDev_ge144`: the lower-tail predicate in
  `windowDev` form.
- `log_two_gt_two_thirds144` (`2/3 < ln 2`, via
  `Real.lt_log_one_add_of_pos`), `log_sixteen_gt_twelve_fifths144`
  (`12/5 < ln 16`), carried `log_eight_le_nine_quarters144`
  (`ln 8 ≤ 9/4`), giving the rational strip `9/4 < 12/5 < ln 16`.
- `toleranceInflationWitness144`: explicit kernel-certified instance
  `(n, ε, x, r) = (600, 1/8, xWitness144, rWitness144)`.
  `xWitness144 = (i.val < 120)` has `weight = 120` (`weight_xWitness144`);
  `rWitness144` carries the constant-599 sample
  (`sigmaWitness144_spec`, `sampleWeight = 0`). Its deviation is
  exactly `120/600 = 1/5`, with `windowDev 600 (1/8) ≤ 1/5 <
  windowDev 600 (1/16)` (`windowDev_600_eighth_le_fifth144`,
  `windowDev_600_sixteenth_gt_fifth144`). Hence the input is
  window-good at `ε/2 = 1/16` and window-bad at `ε = 1/8`.
- `ToleranceInflationGap144` / `toleranceInflationGap144` bundle the
  exact inflation, the anti-monotone inclusion, and the witness. This
  atom is NOT a relabel of `CanonicalPanel143` (it is a quantitative
  statement about two window predicates plus a concrete separating
  input) and NOT an 8th `Dfun89` level (degree budget untouched).

**NEW NAMED REFUSAL (REFUTED in-file).**
`HalfWindowMonotonicityRefusal144` — the reverse inclusion
`WindowGood112 · (ε/2) → WindowGood112 · ε` needed by any monotone
upgrade of Mint143's `morphism_read_transfer143`.
`not_halfWindowMonotonicityRefusal144` refutes it on the explicit
witness; `epsilonAnchor_hypothesis_misses_witness144` records that at
the witness the ε-anchor's hypothesis fails while the ε/2 canonical
reading is demanded. The carried refusal `CoinTransport144`
(= `Mint143.CoinTransport143` = `PanelCoinMismatch142`) remains named
and un-widened.

**Move 2 (IMPORT-OR-ABSENCE).** Mint140's AW15 import remains refuted:
`Mint140.ImportedPrefix140` is discharged (`closureGamma144`), while
the missing ∀ᶠ families clause still requires the absence
(`familiesClause144_of_absence`). No different external frame with
effect-terms characterisation + shadow test is banked in
`closure(Γ)` this loop, so the room BOOKS the named absence
`ExactHalfGateAbsence144` (= `CanonicalPanel143` ≡ `Pointwise143` ≡
`PerCoinGate143` ≡ `RestrictedGate141`), relative to `closure(Γ)`
alone. It still wires the Mint54 chain by application
(`onestep144_of_absence`, `recursive144_of_absence`,
`sharp144_of_absence`, `assembly144_of_absence`,
`tilde144_of_absence`, `synthesis144_of_absence`), and
`familiesClause144_of_absence` connects it to Mint140's ledger.

**What changed vs mint_143:** NEW ATOM (`ToleranceInflationGap144`,
with exact squared inflation and explicit `(600,1/8)` witness), NEW
REFUSAL (`¬ HalfWindowMonotonicityRefusal144` refutes the monotone
transfer route that mint_143 left only as a tolerance-gap refusal),
and NARROWED RESIDUAL (the morphism-transfer route is now
instance-refuted, not merely "does not manufacture ε/2"; the absence
is booked in `closure(Γ)`). Nothing from the `CanonicalPanel143`
equivalence chain was re-derived or re-opened; no 8th `Dfun89` level;
no sliderule re-widening. `mint144_verdict` bundles the conjunction.

## Build receipt

- Wrapper (workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`):
  `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-144 -Command 'cd lean; Set-Item env:LEAN_PATH .;
  lake env lean -R . FrontierB3bMint144.lean -o
  FrontierB3bMint144.olean'` — `BUILD-END owner=mint-144 EXIT=0`,
  0 errors, 0 warnings. The `Set-Item env:LEAN_PATH .` line was
  required because `lake env` omits the local `lean/` directory from
  `LEAN_PATH` while all dependency oleans (`FrontierB3bMint143.olean`
  etc.) live there; the Lean command itself is exactly the specified
  `-R . FrontierB3bMint144.lean -o FrontierB3bMint144.olean`.
- Dependency oleans: Mint126/139/140/141/142/143 `.olean` files were
  already present in `lean/`; no dependency build needed (in-repo Mint
  files only). 0 `sorry`/`admit`/`axiom` declarations; 41 `#print
  axioms` items, each `[propext, choice, Quot.sound]`, 0 `sorryAx`.
- Explicit-file commit of `lean/FrontierB3bMint144.lean` and this
  paper only; no `.olean` committed; sister untracked/modified files
  (incl. `lean/FrontierB3bMint41.lean`) left alone.

## Pathmap addendum

Tier B mint_144 does NOT re-open the room-spent panel-reconciliation
route (`CanonicalPanel142`/`143`). It unbundles a new atom from the
tolerance bookkeeping: the window-good obligation is strictly
anti-monotone in `ε`, with exact squared inflation `10·ln 2 / n` and
an explicit `(600,1/8)` witness lying in
`WindowGood112 · (ε/2) \ WindowGood112 · ε`. The monotone-transfer
hypothesis is REFUTED on that witness. The exact `ε/2` per-canonical-coin
gate remains the single named absence `ExactHalfGateAbsence144` in
`closure(Γ)`; selector (Mint116), full-range (Mint123), numeric-width
(Mint139) and AW15-import (Mint140) routes stay refuted, and the
seven-level `Dfun89` budget (Mint141) is unchanged.

## Tier B open-field list (updated)

1. `ExactHalfGateAbsence144` (= `CanonicalPanel143` =
   `CanonicalPanel142` = `BsetCover143` = `CoinCanon143` =
   `Pointwise143` = `PerCoinGate143` = `RestrictedGate141` = …
   = `Mint112.PointwiseOnWindow112` =
   `RemainingField_Absence_AW15Construction` (Mint140)) — the single
   minimal exact remaining step: one `Dfun89`-bounded gate per
   canonical coin `r` and threshold `j` reading pointwise on
   window-good coins at `ε/2`. Mint_144 books it as a named absence
   in `closure(Γ)`, and instance-refutes the monotone
   `ε → ε/2` transfer (`HalfWindowMonotonicityRefusal144`); the
   fixed sliderule (`n ≤ dfunBound141 n ε`) still closes the
   full-range budget regime (`perCoinGate144_of_budget`).
2. `WindowWidth125` — numeric degree budget REFUTED at `(10,1/8)`
   by mint_139 (`¬ WindowWidth144`, carried).
3. `ProductCoin143` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin142` = `ProductCoin126` = `ProductCoin124`) —
   selector-free panel sufficient condition (chain-connected;
   residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed under
   mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).

## Between-loop aggregate diagnostics (canonical eight-step formula)

- WHERE DID YOU START, AND HOW FAR HAVE YOU COME? Start: `CanonicalPanel143`
  with a numeric tolerance gap (`ε − ε/2 = ε/2 > 0`) and no new
  atom since mint_142. Now: the gap is a witnessed strict set
  inflation (`10·ln2/n`, instance `(600,1/8)`), monotone transfer
  REFUTED, absence booked; the panel field itself did not move.
- WHAT TRACTION HAS BEEN FOUND? Settled: `ClosureGamma144`,
  `ToleranceInflationGap144` (41 trio-only `#print axioms` items),
  `windowGood_antiMono144`, `epsilonAnchor144_of_canonicalPanel143`,
  `toleranceInflationWitness144`,
  `not_halfWindowMonotonicityRefusal144`. Refused: monotone transfer
  (new), `CoinTransport144`, `WindowWidth` (Mint139), AW15 import
  (Mint140), selector (Mint116), full-range (Mint123).
- WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT? Field 1
  `ExactHalfGateAbsence144`: would close by an unconditional
  `Dfun89`-bounded per-coin gate at the ε/2 window outside the
  seven-level budget (or a kernel-checked proof of its negation in
  `closure(Γ)`); no such inhabitant is banked.
- WHAT DID THE AGGREGATE SURFACED (unbundled, one per line)?
  (a) Tolerance as a number vs tolerance as a window-set width;
  (b) monotone-transfer hypothesis failure at a concrete input;
  (c) import ledger prefix vs missing ∀ᶠ families clause;
  (d) fractional coverage `ε/2` as search note, not proof.
- STATUS OF EACH SURFACED QUESTION? (a) MUST remain true
  (`windowDev_sq_half144`, `windowGood_antiMono144`, witnessed);
  (b) EXCLUDED (`not_halfWindowMonotonicityRefusal144`); (c) MUST
  (`closureGamma144`, Mint140 ledger), absence needed; (d) POSSIBLY
  as search heuristic only, never a proof obligation.
- WHICH OF THEM IS A ROOM? Only (the exact ε/2 gate itself) is an
  open room in `closure(Γ)`, and it is ROOM-SPENT on the direct
  panel route; (a) and (c) are forced, (b) is excluded.
- TRAVERSAL: DIAL OR MAGNIFICATION? MAGNIFICATION (zoom in from the
  numeric tolerance mismatch to the window-good set and its explicit
  separating input), not a dial turn on `ε` or `Dfun89`. Residual
  moved as predicted: the transfer route closed on one instance.
- CONTRACTION CHECK: bifurcations = numeric/selector/full-range/
  import/monotone-transfer routes all closed; viable paths in
  `closure(Γ)`: 1 (a genuinely new per-coin gate construction at
  ε/2 outside the budget, or a formal refutation of it). No
  convergence claim.
- SHAPE AS ANSWER: `∀ n ε (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1/4)
  (r : Fin (RrCanon n)) (j : Nat), ∃ P, P.DegreeBound (Dfun89 n ε) ∧
  ∀ x, WindowGood112 n x (ε/2) r → P.eval (oneHotVec x) = thrBit j x`.
  Slots: degree cap fixed, window fixed at ε/2, quantifier order
  `∀ r j ∃ P ∀ x`. Falsifier at the wrong shape: any `∀ x ∃ P`
  per-`x` gate (Mint139's `perXGate139`) or ε-window reading.
- TRANSFER AUDIT: from `EpsilonAnchor144` to `CanonicalPanel143`,
  what carries is degree-bounded reading on ε-good `x`
  (`epsilonAnchor144_of_canonicalPanel143`); what falls off is the
  strict inflation strip
  `WindowGood112 · (ε/2) \ WindowGood112 · ε`, priced at the
  witness `(600,1/8)`; nothing is transported by analogy.
- DEPTH CHECK: deep and narrow; residual localized to one quantifier
  order flip at fixed degree/window, candidate generation is cheap,
  search/rescope is the expensive step.
- DISTANCE CHECK (Doppler): N_before = 1 named open term
  (`CanonicalPanel143`) + 1 un-analysed gap (numeric tolerance);
  N_after = 1 named open term (`ExactHalfGateAbsence144`);
  closed = 1 (monotone-transfer route), spawned = 0 (the witness is
  an atom, not a new field), net = +1 (blueshift in route closure,
  zero movement on the target field). Zoom depth increased by one
  stratum; error_named = `WindowGood112 600 xWitness144 (1/8)
  rWitness144` fails while `(1/8)/2` holds. ETA in loops on field 1
  = unpriced (no closure-rate acceleration; decay toward zero at
  this zoom, so further dial turns would be repetition).
- PATH MAPPING: field 1 node splits by traversal into (i) kernel
  discharged = empty, (ii) priced = `perCoinGate144_of_budget` only,
  (iii) honestly external/open = the single ε/2 per-coin gate
  construction. Monotone-transfer leaf = kernel-refuted.
- MANUFACTURE: manufactured one candidate obstruction (the
  inflation witness) and one candidate route (monotone transfer);
  the ground refuted the route and certified the obstruction.
- COST PROFILE AT DEPTH: cheap manufacture/test of the witness;
  expensive = locating the correct stratum (numeric gap vs set
  inflation). Budget spent on the magnification decision.
- WORK SPLIT: search-heavy on the closure census, minting-heavy once
  the window-good stratum was chosen; no unpriced price labels.
- FIVE NAMED FAILURES CHECK: (i) rooms renaming a closure — avoided by
  declaring `ClosureGamma144` and reporting a new atom + new refusal;
  (ii) anchor read too narrowly — corrected (numeric gap → anti-monotone
  window inflation); (iii) inert vocabulary — every new term is used
  in a kernel theorem; (iv) descriptive pricing — arithmetic
  `10·ln2/n`, `9/4 < 12/5 < ln16`, deviation `1/5` explicit;
  (v) repetition as traction — the room-spent panel route was not
  re-opened.

No P=NP/P!=NP claim.
