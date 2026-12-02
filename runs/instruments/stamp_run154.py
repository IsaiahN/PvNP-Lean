from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 154 - THE BOND CARRIES WHAT THE OPERANDS DO NOT (30 Nov 2026)
Fig 12's bond lines and the Symbols Table are mined as rooms. Governing lines re-opened verbatim:
 - Fig 12 :46-47 "A bond is the typed relation between two operands. There are seven, they are not
   interchangeable, and which one holds is not recoverable from the operands. A recipe that names only
   its ingredients has recorded half of itself."
 - Fig 12 :94-96 "The arrangement is the substance. Two entries with an identical ingredient set are not
   variants of one thing. They are different things whose notation cannot tell them apart, and the
   difference is carried entirely by the bond. Two entries can share every ingredient and be inverses."
 - Fig 12 :99-102 "A bond costs what it could have been... The price of an arrangement is the choice it
   records, so it is logarithmic in the number of bonds available. With one bond type the term is zero...
   the same bargain as the term itself, one level in."
Derived SHAPE: the relation between operands is information the operands do not carry; identity is the
arrangement, not the ingredient multiset; the bond is charged for what it could have been (log in the
bond vocabulary). Test where fields encode the relation explicitly and where they price only ingredients.
Four differing rooms (census-clean; low overlap between seats):
 - chemical isomerism (Berzelius/Liebig-Wohler: same composition, different properties — the original);
 - molecular graphs and cheminformatics (a molecule is a labeled graph, not a multiset of atoms; canonical
   encoding, structure-activity, graph isomorphism);
 - programming-language semantics and AST operators (same leaves, different internal nodes; commutative
   vs noncommutative; the operator's cost in a grammar);
 - natural-language syntax and dependency relations (same words, different relations — dog bites man).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 154 stamped')
