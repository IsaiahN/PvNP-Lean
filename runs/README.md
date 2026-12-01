# The run data

Every script the record produced, organized by purpose. The numbered runs themselves live in
`../record/TETHER_VPVNP_TRANSFER_RECORD.md`; these are the artifacts that produced them.

## toy/

The base machinery. `run177_toy_witness.py` defines the toy world: the dense padded binary
formula encoding for SAT_n, the prefix parser, the satisfiability checker, the subcube
pattern machinery, the cover search, and the antichecker extraction loop. Every other script
imports its head. The brute-force scripts re-derive the map's composition and conditionals
from first principles as cross-checks.

Note: `max_patterns_avoiding` in run177 carried bug 7 (found run 190): the original
leftmost-star-first recursion enumerated only prefix-ordered patterns (16 of 5,921 admissible
ones at n = 8 with 3 off points), which produced a false WITNESS verdict at rung 4. It is
fixed to the complete 3^n enumeration. The rung 1-3 receipts never depended on it.

## extraction/

The per-rung antichecker extractions. `extract_A8.py` (run 186's predecessor),
`extract_n10.py`, `rung3_extract.py` (the 6-point A6, run 189), `rung4_extract.py` (the s = 4
extraction, run 190, re-run after the bug fix), and `probe177.py` (the first instantiation probe).

## generators/

The Lean proof generators. `gen_rung2_v10.py` is the current rung-2 generator (the
Pointwise3/stepSat/geo_gen structure); v2 through v9 are the iteration history (the record
documents what each attempt taught). `gen_rung3.py` generates Rung3.lean including the
programmatically emitted 4-points/3-cubes pigeonhole tree. The pigeonhole generator
generalizes to k points and s cubes.

## closures/

The run-closure scripts: each stamps the record, updates the census, appends the HTML ledger
row, and extends the SVG footer, then validates. One per numbered run from 18 onward.

## verification/

The checkers and fixers. `verify_rung4_bug.py` demonstrates bug 7 (the hand-built 4-term DNF
correct on the premature 8-point set, the co-coverable pair, and the enumeration gap).
`fix_svg_footer.py` and `make_svg_check.py` are the SVG validation tooling (the 320 elements /
0 outside-labels criterion with getBBox over all text elements).

## build/

`build_rung_nav.py`: the ladder navigation builder for the record.
