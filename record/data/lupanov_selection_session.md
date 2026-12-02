# THE LUPANOV-SELECTION SESSION — the counting-selection argument's precise form
## the record's Next-Move item 3: the preservation-argument's mechanism with the mature layer

**Status:** SESSION DRAFT (run 292). Provenance: run 269 (the user's pointer — the
Lupanov-selection argument's candidate content = counting-selection; Mathlib is the
free/open-source mature layer), the G-cell skeleton (`song_circuit_forms.md` §1), the
body draft's B1/B3, the Shannon–Lupanov volume ceiling (the Song's S5-circuit FACT row).
**Discipline:** every claim below is a candidate mechanism — a FILTER. Nothing here is
proven; no P vs NP claim is made or implied.

---

## 1. WHAT THE LUPANOV-SELECTION IS IN OUR FRAME

Lupanov's construction behind the (1±o(1))·2ⁿ/n Shannon–Lupanov circuit bound works by
**counting-selection**: partition the input cube into blocks; for each block, store the
function's behavior by SELECTING which of the (countably many) local patterns the block
realizes — the count of possible block-behaviors bounds the description length, and the
selection is the mechanism that converts a counting bound into a CONSTRUCTIVE encoding.

The record's use (run 269): this same counting-selection shape is the candidate
mechanism for the two constructive obligations the program's candidates carry:

- **the body's B3 (selection-correctness):** the toy rule's selection of the next
  point p must be PROVABLY correct (separation + domain) — the selection's
  correctness lemma, not a search heuristic;
- **the G-cell's P3 (the constructive increment):** R^circ_s's R4 obligation — a
  poly-time rule that FINDS the next block/weight. Counting-selection is the
  candidate: the next increment is selected from a COUNTED family, the count
  bound guaranteeing the family contains a valid increment without searching it.

## 2. THE PRECISE FORM (the counting-selection lemma, substrate-free)

**Counting-Selection Lemma (candidate).** Let ℱ be a finite family of candidate
increments (blocks, points, or weight-moves) with a validity predicate V (the
separation test / the μ-consistency check). If a counting bound shows
|{f ∈ ℱ : ¬V(f)}| < |ℱ| — strictly fewer invalid than total — then a valid increment
EXISTS, and (the selection half) a fixed enumeration of ℱ finds one at index ≤ the
count bound: the selection is deterministic, enumerable, and its cost is
|ℱ| · (V's check cost).

- **In the toy (B3):** ℱ = the ON-point candidates at rung s+1; V = off-separated
  from every A_s point + label ON. The sparsity datum (|A_s| ≪ 2ⁿ) is the count
  bound's empirical shadow; the LEMMA's work is turning it into an actual count.
- **In the circuit candidate (P3):** ℱ = the test-set W_n's blocks (plus the
  weight-move family); V = the μ-increment validity (R3/R4). The count bound's
  circuit-side source is the Lupanov-type block counting — the volume ceiling's own
  construction read as a selection lemma.

## 3. THE MATURE LAYER (Mathlib's role, per run 269's corrections)

Mathlib is FREE and open-source — the lockstep pin (v4.36.0) is already in the
lakefile. The mature pieces the body's blocks consume:

- **LP duality / linear algebra** (`Mathlib.LinearAlgebra`, the simplex/LP material)
  → B1's unit-extension lemma's weak-duality half (the du-012 satellite's mature
  twin) and the strong-duality formalization;
- **finite counting / cardinality** (`Mathlib.Data.Fintype`, `Finset` API)
  → the counting-selection lemma's |ℱ|-arithmetic, mechanically;
- **the imports stay ISOLATED** (the dual-lake architecture, runs 269–270): the
  13 core receipts remain Mathlib-free; the body-blocks' Mathlib imports live in
  their own files (a `MathlibBridge` layer), so the core's axiom-footprint
  ([propext, Quot.sound] + the Classical.choice notes) is untouched.

**The build-mechanics note (run 291's lesson, load-bearing):** the Mathlib-dependent
body-blocks will compile in their own module files — the file-split architecture
generalizes: one block, one file, one banked `.olean`; a crash costs one block.

## 4. THE SESSION'S PRE-REGISTERED PREDICTIONS (FILTERS)

- **PS-1:** the counting-selection lemma, formalized on the toy's cover system,
  yields B3's selection-correctness with the enumeration cost polynomial in |ℱ| —
  testable at the toy's n ≤ 14 ground directly.
- **PS-2:** the same lemma transplanted to the circuit candidate's W_n blocks
  yields a constructive R4 at toy scale (n ≤ 5) — the G-cell's P3 unblocked.
- **PS-3 (the falsifier):** if the counting bound CANNOT be made strict (the
  invalid count reaches |ℱ| at some reachable rung), the selection fails and the
  rule's existence must come from a different mechanism — the sparsity argument's
  probabilistic form would be the fallback, at the cost of the constructive
  selection half.

## 5. THE HONESTY LEDGER

- The Lupanov bound itself is literature's FACT (the Song's S5-circuit sizes row) —
  cited as the construction's precedent, NOT as an instance of the song.
- The counting-selection lemma is UNFORMALIZED — this file states its shape, its
  two consumption sites, and its falsifier; the Lean block follows the paper gate.
- The granularity audit: this session covers BOTH consumption sites (B3 toy-side,
  P3 circuit-side) in one lemma form — class-level, per the standing law.

*Circle unchanged. No P vs NP claim.*
