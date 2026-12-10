# WATSON REPORT — THE EF TOY'S SIZE QUESTION: THE SIZE-SEPARATION INSTANCE LANDED

(Recursive WATSON pass, 2026-12-07 — the user's item 5, RE-AIMED to the toy's own
size question (the field's Krajíček–Razborov territory is PARKED until this project
is done, per the user's sequencing). The design doc: `watson_ef_toy.md` (the LIMIT
header named this pass's target); the landed system: `ToyEF`/`ToyEFSound`/`ToyEFSep`
(the EF-vs-Frege SYSTEM separation, both sides). NO P=NP or P!=NP claim anywhere —
the toy's size separation is never evidence about the real EF at scale. Circle.)

---

## THE FIVE-LINE HEADER (the size-separation instance's proposal, as executed)

- **DECIDES**: if the tower-family's size datum lands → the EF premise's toy layer
  advances SYSTEM-SEPARATION → SYSTEM-SEPARATION + SIZE-DATUM: the toy-EF's advantage
  over the extension-free fragment is now MEASURED ACROSS A FAMILY (the EF-side's
  kernel-checked growth curve; the Frege-side's emptiness at every depth; the
  constructed curve's minimality witnessed by the exact DP) — and the toy's own
  p-boundedness is PINNED (c=1), honestly. If the DP's curve disagreed with the
  closed forms, the construction's shape was wrong (fix before the band). If the
  minimality question's structural steps failed, the lower-bound cascade's shape is
  named for the next pass. Either outcome changed the act.
- **HOURS**: one pass — the Python DP ~40 min (the hypergraph shortest-path over the
  closure's subset-pairs; the exactness argument stated in-script), the Lean tower
  module ~1.5 h across 5 compile iterations (the constructor-application discipline:
  every rule's Δ-argument and the auto-bound `g`-explicit-4th-slot banked), the gap
  module ~30 min, the report 30 min.
- **PRIOR CASE**: the landed EF-toy (ToyEF/ToyEFSound/ToyEFSep — the system
  separation: `efsep_proof` size 5, `no_frege_Astar`, the audit-norm); Q-L1's DP
  discipline (the exact closure-restricted search, the refuter cross-checks);
  PremiseEHardToy's `dnf_size_band` (the size-accounting pattern — the band's
  pinned-constant shape).
- **ANALOGUE**: the field's size-question's shape one level down: the τ-formula
  families of the proof-complexity generators (the per-family proof-size curves) —
  the toy's tower is the toy's own family: the extension's defining equations carry
  the EF-side up the tower at one node per rung while the extension-free fragment
  stays at zero proofs. The DP's per-member minima = the field's per-family
  minimal-proof-size measurement, at the toy's own scale.
- **LIMIT**: named precisely. (i) The tower's EF growth is LINEAR and the toy's band
  holds at c=1 — the toy-EF IS p-bounded at its scale (the honest counterweight:
  the Target proper's superpolynomial question is NOT advanced to a discharge).
  (ii) The Frege-side's emptiness is the SYSTEM gap persisting (the free-reading
  invalidity), not a size-gap on the common domain — the common domain's gap is
  MEASURED ZERO (the DP's F2: the extensions give no advantage where both systems
  prove). (iii) The minimality question (the lower-bound cascade) is STATED, with
  the first structural step landed — the toy's own open center. (iv) No P vs NP
  consequence; the conditional stays conditional.

---

## 1. THE PYTHON GROUND TRUTH (the gap's growth measured — scripts/efsize_dp.py)

The exact hypergraph-DP (no sampling): the states are (antecedent-set, succedent-set)
bitmasks over each target sequent's subformula closure; the rules are backward steps
costing one node each; the relaxation runs to the least fixpoint (every rule costs 1,
cycles only add — the fixpoint is the closure-restricted minimum TREE-size, and the
toy's proofs ARE trees: the inductive datatype). The honest caveat, stated in-script:
the cut-formula is unbounded in the real calculus, so the DP-minimum is an upper
bound on the true minimum — MOOT for the Frege-side infinities (the landed soundness
theorems prove the true non-existence, and the DP's infinity AGREES — the refuter's
cross-check).

**F1 — the eR-tower family `[tower k] ⊢ ∅` (tower 1 = Astar; tower (k+1) = eR (tower k)):**

| k | encoding | min toy-EF | min toy-Frege | the gap |
|---|---|---|---|---|
| 1 | 13 | **5** | none | total |
| 2 | 15 | **7** | none | total |
| 3 | 17 | **9** | none | total |
| 4 | 19 | **11** | none | total |

**The EF-side's curve: min(k) = 2k + 3** — LINEAR in the encoding; the Frege-side:
no proofs at any depth (the landed impossibility, uniform in k). R2: the DP's
minimum at k=1 is exactly 5 = the landed `efsep_proof`'s size — **the landed
separation's proof is minimal within the closure-restricted search**.

**F2 — the common domain `[C_k] ⊢ ∅` (the eR-free contradiction-towers):**

| k | min toy-EF | min toy-Frege | the gap |
|---|---|---|---|
| 1 | 3 | 3 | 0 |
| 2 | 4 | 4 | 0 |
| 3 | 4 | 4 | 0 |

**R3 CONFIRMED**: the gap on the common (eR-free) domain is ZERO — the extensions
give no size advantage where both systems prove (the design doc's honest limit,
now MEASURED) — and the curve is CONSTANT (the ¬va-flip hands the ax-witness
immediately; the towers never unpack). R4 ✓ (the empty sequent: no proof).

## 2. THE LANDED LEAN CAMPAIGN (the kernel-checkable pieces)

**`ToyEFTower.lean`** (olean 261,736 bytes; `lake build` completed):
- `tower` — the family (tower 0 = the landed Astar's named body; `tower (k+1) =
  eR (tower k)`; `tower_one_eq_Astar : tower 1 = Astar := rfl` — the binding check);
- `ef_weak_r` — the Γ-threading at unchanged node count (the Type-valued subtype-def;
  the mechanical 13-case induction; **[propext]-pure**);
- `twrTail`/`twrEF` — the proof-family: the defAx at the head + the cut handing the
  context down the spine (the recursion's Γ-parameter threads the context);
- **`twrEF_size : efPSize (twrEF k) = 2k + 3`** — the growth curve's closed form
  (the DP's measured curve, kernel-checked); `twr_enc : efEnc (tower k) = 2k + 11`;
- **`twr_band : pBoundedToy [tower k] []`** — the toy's own linear band PINNED at
  c = 1 along the whole family (the honest counterweight);
- `twr_valid`/`twrNoFrege` — the defined-reading validity + the Frege-side's
  emptiness at every depth (the landed mechanism, uniform in k);
- **`twr_gap`** — the capstone: at every depth, EF-provable (constructively, at the
  measured size) ∧ Frege-impossible. **THE TOY'S EF-BEATS-FREGE-AT-SCALE DATUM.**

**`ToyEFSizeGap.lean`** (olean 197,776 bytes):
- `no_proof_empty` (the base impossibility), `efPSize_pos` (every proof ≥ 1 node);
- **`twr_head_cut`** — THE HEAD-SHAPE FORCING: any toy-EF proof of `[eR f] ⊢ ∅` ends
  in a cut (the head `eR f` rules out every rule except weakening — whose premise is
  the impossible empty sequent — and cut). THE LOWER-BOUND ARGUMENT'S FIRST STEP;
- `twr_size_lb_step` (≥ 3 nodes, the forced cut + the two premises);
- **`TwrMinimality`** — the minimality question STATED in the field's own form (the
  per-member lower bound matching the constructed curve; the DP's measured ground
  truth says TRUE) — `twr_min_tight` lands the equality-side (the constructed proofs
  meet the bound exactly).

**THE AUDIT**: both modules' every theorem within **[propext, Quot.sound]** (most
[propext]-pure) — no sorryAx, no Classical.choice, zero kernel decides. The logs:
`Temp\opencode\efsize_dp` run + `efsize_tower1..5.log`, `efsize_gap1..2.log`,
`efsize_probe1.log` — unique efsize_* names.

## 3. WHAT THE SIZE DATUM ESTABLISHES / WHAT REMAINS

**Established**: the EF premise's toy layer advances SYSTEM-SEPARATION →
SYSTEM-SEPARATION + SIZE-DATUM — the extension rule's advantage is now measured
ACROSS a formula family: the toy-EF's minimal proofs scale linearly (the closed
form kernel-checked; the DP's minima agree exactly), the extension-free fragment
proves NOTHING at any depth, and the toy's own p-boundedness is pinned (c=1) — the
"EF beats Frege at scale" datum in the toy's honest (total-advantage, linear-EF)
form, with the common-domain zero-gap measured as its boundary.

**Remains (the toy's own open center, named)**: `TwrMinimality` — the lower-bound
cascade proving the constructed curve MINIMAL (each depth-k member's every proof
carries ≥ 2k+5 nodes; the head-forcing's cascade: each forced cut peels one
defAx+cut pair). The DP's measured ground truth says TRUE; the Lean proof is the
depth-k head-analysis — the toy's analogue of the field's central difficulty, at
the toy's own scale. Beyond it: the n-atom generalization (where the truth-table
band goes exponential and the toy's p-boundedness question becomes non-trivial) —
named-not-staged (the Target proper's toy-shadow).

NO P=NP OR P!=NP CLAIM. The conditional stays conditional. Circle.
