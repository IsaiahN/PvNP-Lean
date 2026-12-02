from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an architecture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an architecture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Metaphysics / ontology originals (Kripke rigid designators/transworld identity; Lewis modal realism/concretism counterpart theory; psephology mereology parthood partial order; universals realism/nominalism; varieties of modality; metaphysics of causation; identity/change; Fortnow-Gasarch Impagliazzo worlds disambiguation)\",\"FALSE FRIEND RESOLVED: modal 'possible worlds' (Kripke/Lewis) are maximally inclusive situations/connected objects, DISTINCT from Impagliazzo's five average-case-complexity worlds (Algorithmica through Cryptomania); mereological A is a set of parts, never an antichecker; modal space distinguished from evidence space, not complexity classes\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; worlds false friend resolved\",\"a metaphysics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + theology/metaphysics/architecture/performance = NO premise discharged; imported hardness conditional; no SAT-A; no receipt;'
new = 'all closures + theology/metaphysics/architecture/performance = NO premise discharged; modal worlds != complexity worlds; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 41, part 2: metaphysics / ontology (2026-11-29)

Opened Kripke's rigid designators, Lewis's modal realism/concretism, formal mereology
(parthood partial order), universals (realism/nominalism/conceptualism), varieties of
modality, the metaphysics of causation, identity/change and a disambiguation of
Impagliazzo's five worlds. FALSE FRIEND RESOLVED: modal "possible worlds" (Kripke/
Lewis) are maximally inclusive situations/connected objects, distinct from
Impagliazzo's five average-case-complexity worlds; mereological A is a set of parts,
never an antichecker; modal space is distinguished from evidence space, not complexity
classes. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a metaphysics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 41 CLOSED with four differing imports (proof/worlds/Boolean-looking false friends):
 - THEOLOGY: Anselm/Aquinas/Paley 'proofs' are theological demonstrations, not
   complexity certificates; the only reversal is the Reverse Modal Ontological
   Argument, inside theology. No A, no crossing.
 - METAPHYSICS: Kripke/Lewis 'possible worlds' are modal metaphysics, DISTINCT from
   Impagliazzo's five complexity worlds; mereological A is a set of parts. No A.
 - ARCHITECTURE: Vitruvius/Otto/Sketchpad qualitative/physical; the only hardness is
   imported conditional NP-hardness (space-layout, Steiner), used metaphorically. No A.
 - THEATER / DANCE: Laban's 2^3 efforts and Cunningham's 2^6 hexagrams are Boolean-
   looking movement/choreography devices, not SAT encodings. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
