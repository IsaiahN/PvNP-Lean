# WATSON loop item1_13 - class 1b spectra (2^size, size^2 clocks at sizes 3,4)

QUESTION: At clock=2^size and clock=size^2, sizes 3 and 4, do
empty-oracle and oracle spectra separate (A4 independent), or
coincide on tested points (attainability plausibly derivable)?
Effect terms: separating spectra would give a fourth evasion
class. Coinciding spectra with a padding derivation would demote
A4 for exponential/quadratic size clocks, leaving clock=size
(item1_08) as the only size-clock independence.

DOMAIN CENSUS (per object, never averaged):
- D1 s=3 spectra: actors exactList 3 (80 codes), fuels 8 and 9,
  masks 256/512 over query values < fuel; currency query counts;
  anchor `size3_F8_empty_all`, `size3_F8_oracle_all`,
  `size3_F9_empty_all`, `size3_F9_oracle_all` (native_decide).
- D2 s=4 spectra: actors exactList 4 (230 codes), fuel 16
  (2^4=size^2); currency query counts; anchor
  `size4_F16_empty_all` (native_decide, empty side) plus compiled
  smart-mask oracle probe (44 masks, evidence grade only).
- D3 padding derivation: actors pumpCode + pair-with-zero junk
  padding; currency exact-size attainability for small q';
  anchor `tmCost_pair_zero`, `padPair_tmCost`,
  `attainable_sizeClock_small` (kernel trio).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-12. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Compiled #eval spectra this loop (removed probes, values:
  s=3 F=8 empty q {0,1,2,3,5} = oracle q over all 256 masks;
  s=3 F=9 same set over all 512 masks; s=4 F=16 empty
  {0,1,2,3,4,5,6,8,9} = oracle over 44 smart masks): prediction
  - no separation at tested points. Corroborated by the
  native_decide theorems at s=3 (both fuels, exhaustive masks
  over live query values < fuel, since query nodes guard their
  input to < fuel) and s=4 empty side.
- Kernel decide status: whole-table and chunk decides over
  generated lists failed to reduce (item1_08 record; retried
  forms stuck on generation beta-redexes), so spectrum chunks
  here are `native_decide` with axiom
  `*.native_decide.ax_1_1` (Lean.ofReduceBool), disclosed in
  file comments, this record, and the ledger. Every other new
  theorem this loop is kernel standard trio.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (class 1b only, scoped per function/size):
- s=3, F=8 (=2^3) and F=9 (=3^2): spectra COINCIDE exactly on
  tested exhaustive points: empty and oracle (all masks over
  live query values) both attain exactly q in {0,1,2,3,5}
  (native_decide theorems above). No gap; A4 independent
  evasion does not exist at these points.
- s=4, F=16 (=2^4=4^2): empty spectrum exactly
  {0,1,2,3,4,5,6,8,9} (native_decide); oracle side over 44
  smart masks (compiled probe only) attains the same set, no
  separation found. Full-mask oracle spectrum at s=4 UNKNOWN:
  named experiment, symbolic/path-sensitive spectrum
  computation per code (masks only matter at encountered query
  values) or full 65536-mask native_decide (estimated cost in
  ledger terms: 230 codes x 16 inputs x 65536 masks).
- Derivation attempt (kernel trio): `attainable_sizeClock_small`
  - for any size clock F with F(s)>=1, every q' with
  2q'+1<=s and matching parity is empty-attainable at exact
  size s (pumpCode padded by pair-with-zero, tmCost preserved
  exactly). This removes pump-closure hypotheses in the
  small-q' regime. The large-q' regime (prec amplification:
  q' up to 9 at s=4) has no padding derivation: pair padding
  grows size, prec pumps are the empty-side saturators and a
  general saturation lemma (empty spectrum at (s,2^s) reaches
  every oracle-attained q') is the named missing experiment.
- Class verdict: UNKNOWN in general for 2^size/size^2 (spectra
  coincide on all tested points; partial derivation kernel;
  full derivation blocked on prec saturation), NOT separation.
  Distinct from clock=size (item1_08) where fuel=size starves
  prec pumps. Docs and ledger updated accordingly.
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0,
0 sorryAx; spectrum theorems carry disclosed native_decide
axiom, padding/attainability theorems standard trio.
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound.

Closures searched: s=3 exhaustive spectra (both fuels), s=4
empty spectrum and smart-mask oracle probe, padding lemmas.
Not searched: s=4 full masks, s>=5, TM2-consumed clocks.
