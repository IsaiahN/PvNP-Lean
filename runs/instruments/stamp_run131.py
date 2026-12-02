from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 131 - THE BOND: THE UNRECORDED HALF OF A COMPOSITION (2026-11-29)
Fig 12 (The Bond) is mined as rooms for the first time. Governing lines re-opened verbatim:
 - Fig 12 :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the
   half nothing was recording."
 - Fig 12 :12-17 Melt / Freeze / Boil — "three different changes, one written formula... the ingredients
   are recorded and the arrangement is not... the parts are not the thing."
 - Fig 12 :22-27 symmetric bond: "one substance... a search enumerates every spelling and counts each
   one as a candidate → a bigger space, not a bigger vocabulary."
 - Fig 12 :40-44 "same two atoms, three substances... one bond type costs nothing; seven cost 2.8 bits
   each → the arrangement is priced or it is free."
 - Fig 12 :46-48 "A bond is the typed relation between two operands. There are seven, they are not
   interchangeable, and which one holds is not recoverable from the operands. A recipe that names only
   its ingredients has recorded half of itself."
 - Fig 12 :94-98 "The arrangement is the substance... Two entries can share every ingredient and be
   inverses of one another... Chemistry hit it first: silver fulminate and silver cyanate have the same
   composition and different properties... isomerism."
 - Fig 12 :99-102 "A bond costs what it could have been... minimum description length applied to the
   relation rather than to the operands."
Derived SHAPE: test typed relations rather than ingredient lists — same atoms under different bonds are
different substances, sometimes inverses, and the bond must be priced. Four differing rooms (census-clean):
 - chemical isomerism (silver fulminate/cyanate, Liebig-Wohler, Berzelius — the figure's own example);
 - entity-relationship and graph schemas (same nodes, different typed edges, different meaning);
 - abstract syntax trees vs bag-of-words (same tokens, different structure, different program/meaning);
 - logical connectives and operator scope (same propositions under different bonds; negation as eighth
   operator, not a bond).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 131 stamped')
