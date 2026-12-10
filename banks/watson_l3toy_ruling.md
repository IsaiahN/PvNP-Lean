# WATSON L3-TOY RULING — the A→Boolean crossing's toy instance: the class + the datum

(WATSON design pass, 2026-12-07, for the TERMINAL ITEM: the A→Boolean crossing's TOY
INSTANCE — the circuit-class campaign's design. THE DECIDES LINE WAS EMPTY; this pass
fills it. THE REAL CROSSING STAYS PARKED by the record's protocol (the watson_terminal
ruling's rung 9, class (c)); the toy instance is what's stageable. NO P=NP or P!=NP
claim anywhere — the toy instance is never evidence about the real crossing.)

---

## THE CENSUS FIRST — what LCirc's catalog exactly is, and what is landed

- **LCirc's exact class** (CircuitSubstrate.lean): gate TREES over the indexed inputs —
  `vz i` (the input wire), the constants `tt`/`ff`, unary `ng`, binary `cj` (AND) and
  `ds` (OR) — i.e., UNRESTRICTED De Morgan FORMULAS: arbitrary depth, fan-in ≤ 2,
  fan-out via structural sharing (tree size = node count), NO XOR. The constraints
  catalog's entries: `l3Eval` (the total structural evaluation), `l3Size`/`l3Depth`
  (the tree measures), `l3Arity2` (the fan-in ≤ 2 by construction), `SatNCirc`
  (SAT_n stated as a circuit-computed function), `L3DNFEmbedding` (the DNF
  transcription's exactness — PROVED in CircuitSubstrateEmbed: `l3Eval (l3DNF terms)
  = dnfVal terms` at equal lengths).
- **The parked statement-shape** (CircuitSubstrate.lean): `L3Resistance n s b := ∃ cert,
  (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2(s+1) ∧ ∀ C : LCirc, l3Size C ≤ b →
  ∃ a ∈ cert, l3Eval C a ≠ satOfBits a` — a statement-shape with NO instance.
- **The landed resistance data** (the E-hardness toy, PremiseEHardToy.lean): the
  DNF-instrument instances `hard_side_n8 : HardSide 8 5 131` (Cert5, from the landed
  receipt_rung5) and `hard_side_n10 : HardSide 10 12 373` (A12w, from
  no_correct_12_dnf) — the size-accounting pair `dnf_size_band` — the pattern proven.
- **The Q10 sweep's anchor** (watson_q10_literature.md): the antichecker object exists
  in the literature (Lipton–Young 1994; Krajíček 2017's definition; OPS 2019/2021) for
  GENERAL circuits as EXISTENCE statements; the toy's delta: EXPLICIT kernel-certified
  constructions at a named instrument. The crossing-toy instance continues that delta.

## THE PROPOSAL — the class + the datum

**THE CLASS: LCirc ITSELF** — the circuit instrument's exact catalog (the honest
strongest statement; candidate (c) of the brief). The two sub-candidates are priced:
- (a) the small depth-3 class (the DNF circuits' OR-composition): OR-closed DNFs are
  just bigger DNFs (the terms' union); the AND-composition's cross-product IS
  interesting (the AND-OR tree's exponential DNF blowup — the classic) but as a
  SEPARATE class it is subsumed by LCirc at the toy scale.
- (b) the CNF⊕-toy class (the parity-augmented): LCirc has NO XOR gate — a
  parity-augmented class is a NEW instrument (a new language definition + eval +
  embedding) — hours-to-days, and the toy's certified data (the DNF rungs) does not
  price it. PARKED (the honest note).
- **(c) chosen**: the resistance quantifier runs over ALL of LCirc — no class-carving,
  the catalog's exact constraints as the statement's own scope.

**THE DATUM: Cert5 (the landed n=8 rung-5 certificate, 10 rows) vs the size-≤3
LCirc circuits.** The scan route: the size-exact enumeration (`allE`) CONSTRUCTED in
Lean (the landed allPat/allW completeness-by-construction pattern), the decided scan
over it, and the membership lemma (every circuit with `l3Size ≤ k` is in `allE k`) —
the completeness is the scan's own bridge to the ∀-quantifier. The size budget:
b = 3 (the enumeration's 9,040 circuits — the decide ~2M evals, minutes); the
larger-b scale is the honest exponential boundary (the size-4 count ~190k, the
size-5 ~10M+ — the scale-chain's named limit).

**THE SECOND TIER (already landed, restated as the family member)**: the DNF-fragment
resistance at the rung-5 size window — `hard_side_n8 : HardSide 8 5 131` IS the
DNF-representable-circuit resistance in the E-hardness toy's units; the scale-chain
restates it as the L3Resistance-family's fragment member (the same certificate, the
same b-window, the l3dnf_embedding's exactness as the bridge). The two-tier honest
form: the FULL-class instance at b=3 (the scan), the DNF-fragment instance at b=131
(the rungs).

## THE FIVE-LINE HEADER

- **DECIDES**: if the scan lands (the Python ground + the Lean decide) → L3Resistance
  has its FIRST INSTANCE — the crossing's vocabulary+datum layer complete: the parked
  statement-shape exercised at the toy scale with the circuit instrument's exact
  catalog; the real crossing remains the record's protocol (the toy instance is the
  vocabulary's exercise, never the crossing's evidence). If the scan FAILS (a
  size-≤3 circuit correct on Cert5 — the pre-registered refuter) → the datum banks as
  the NEGATIVE (the resistance's boundary datum: the size threshold's location — the
  falsifier discipline's both-outcomes-banked table) — either way the vocabulary+datum
  complete. A ≠ B → run it.
- **HOURS**: hours (the E-hardness cadence): the enumeration def ~50 lines; the scan
  ~20; the membership lemma ~60 (6 constructor cases × the size arithmetic); the
  instance ~40; the DNF-fragment restatement ~40; the Python ground ~100 lines run
  once. NO chunking (the decide ~2M evals — under one landed chunk's cost).
- **PRIOR CASE**: the DNF rungs' receipts (the mass-argument certificates — the toy's
  resistance data's home); the l3dnf_embedding's exactness (the transcription's
  bridge); PremiseEHardToy's HardSide instances (the resistance-in-size-units
  pattern); the landed allPat/allW scan pattern (the completeness-by-construction);
  the Q10 sweep's antichecker genealogy (Lipton–Young → Krajíček → OPS — the toy's
  instance continues the literature's object at a named instrument).
- **ANALOGUE**: the circuit-class lower bounds' standard candidates at toy scale —
  the AND-OR tree's exponential DNF blowup (the classic — the toy's honest scale
  note); the literature's anticheckers (Q10's anchors); Tarsi's lemma's subcube-cover
  lower bounds (Filmus et al. 2023 — the subcube-geometry's neighborhood).
- **LIMIT**: the toy scale (n=8, the 10-point certificate, b=3 for the full class +
  the DNF-fragment at b=131); the enumeration's exponential b-growth (the honest
  scale boundary); the certificate's 2(s+1) size bound met (10 ≤ 12 ✓); the class's
  fan-out convention (tree size — the DAG accounting is the catalog's follow-up);
  NO P=NP or P≠NP claim — the instance is the toy's, never evidence about the real
  crossing, and the antichecker term is the literature's (the Q10 genealogy).

## THE REFUTER, PRE-REGISTERED

What would refute the resistance datum: a size-≤3 LCirc circuit whose values on
Cert5's 10 rows equal satOfBits on those rows (the cert-value-vector = the SAT-
column). The Python ground scan checks this BEFORE any Lean (the flat route's
pattern); if found, the datum banks as the negative and the instance's Lean campaign
pivots to the boundary datum (the threshold's location). The negative is
instructive either way: the resistance's boundary IS the toy's honest scale content.

## THE DECIDE-COST MAP (chunking FIRST — before the first compile)

| Piece | Size | Kernel decides | Cost |
|---|---|---|---|
| the size-exact enumeration `allE` | the size-1: 10; size-2: 210; size-3: ~8,820; cumulative ≤3: ~9,040 | the scan's decide: ~9k circuits × 10 rows × ~3-node evals × 8 bits ≈ 2M evals | minutes, NO chunking (under one landed chunk's cost) |
| the membership lemma | 6 constructor cases × the size arithmetic | none | minutes |
| the L3Resistance instance | one ⟨·⟩ assembly | none | trivial |
| the DNF-fragment restatement | from the landed hard_side_n8/dnf_size_band | none | minutes |
| the audit | #print axioms × 4-5 | none | seconds |

The eraseDups ban: NOT APPLICABLE (the enumeration is dedup-free by construction —
the syntactic circuits, duplicates carried; the Python ground reports the dedup
stats for honesty only). The b-growth probe: the size-4 count ~190k (the Python
ground measures) — the scale-chain's b=4 is ~20× the decide — the named boundary.

## THE STAGED LEAN CAMPAIGN (the files, ready-to-compile)

1. `LeanReceipts/L3ToyEnum.lean` — `allE : Nat → List LCirc` (the size-exact
   enumeration, the atoms + the ng/cj/ds split closures); the membership lemma
   (`l3Size C ≤ k → C ∈ allE k` — hmm, the cumulative form: `allLE k = the union` —
   the design detail: the cumulative `allLE` built from the exact lists, the
   membership by the size induction); the scan theorem
   (`(allLE 3).all (fun C => ∃ a ∈ Cert5, l3Eval C a ≠ satOfBits a) = true`).
2. `LeanReceipts/L3ToyInstance.lean` — `l3resistance_full : L3Resistance 8 5 3` (the
   scan + the membership lemma assembled); the DNF-fragment member restatement
   (`l3resistance_dnf_8 : the HardSide-form = the L3Resistance-family's fragment
   member`, from the landed hard_side_n8); the honest-boundary docstrings.
3. `scripts/l3toy_ground.py` — the Python ground truth (RUN, before the Lean).
4. `scripts/PrintAxiomsL3Toy.lean` — the axiom audit (the certified norm).

The name-collision guard: `L3Toy*` grep-verified absent ✓; `LCirc`/`l3Eval`/`Cert5`
are the landed names (imported, never redefined).

NO P=NP OR P!=NP CLAIM. The filters remain filters. Circle.
