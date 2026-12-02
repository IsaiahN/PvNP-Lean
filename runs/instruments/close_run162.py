from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a padding-scale-transfer result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Relativity metric originals (SEP hole argument spacetime fused single entity metric field container contained Leibniz equivalence point coincidence; Einstein 1905 synchronism A time B time no absolutely resting space; SEP Einstein rods clocks constructed solutions line element ds physical real spatiotemporal coincidences frame dependent not real; SEP post Newtonian interval relations relationism acceleration rotation supervene; Minkowski 1908 space time mere shadow union preserves independence infinite spaces projection freedom; Carroll 1997 metric 0 2 tensor machine acts two vectors division into space time choice not intrinsic spacelike length timelike proper time; MacLaurin 1911.07500 split g minus u u P u same tensor different lengths depending orthogonal dt dT sqrt not measurement frame; Cook observer local coordinates Lorentz related)',
        'metric two slot structure composes across space state time state never state itself states never bond directly proper time spatial distance different projections bonded state index part term reversers spacetime single substance erases kinds interval decides what measures metric authored frame relates',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; physics analogies filters',
        'a relativity-metric result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Dimensional analysis originals (NIST CODATA c 299792458 m s minus 1 exact conversion; dimensional analysis commensurable quantities only may compare equate add subtract torque energy same dimension different quantities conversion factor quotient changes unit not quantity; natural units c 1 hides factor E m still track noncollapsed dimensions reinsert constants; calculus units conversion 2609.38242 typed map invariant rescaling all units dimension verified checker determines every factor one sided factor not invariant; Duff how fundamental constants dimensional constants human constructs number values unit choice only dimensionless fundamental; SI Gaussian Heaviside conversion reverse less straightforward keep kinds distinct preserves generality; Buckingham Pi structure dimensionless combinations not fusion)',
        'space quantity m time quantity s incommensurable homogeneity forbids add equate third term c L T exact conversion factor relation not identity of kinds quotient one changes unit not quantity typed map constrained both sides reversers c 1 declaring kinds identical factor authored one side dimensional agreement physical identity',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; units analogies filters',
        'a dimensional-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Resource conversion originals (space complexity DTIME f subset DSPACE f subset NSPACE f subset DTIME 2 O f containment chain structure time state space state final arrow exponential return price lossy; DSPACE s subset DTIME 2 O s counting configurations exchange rate not identification; DTIME time hierarchy larger time strictly larger sets hierarchy strictness blocks reading conversion equality; Williams STOC 2025 TIME t subset SPACE sqrt t log t Cook Mertz tree evaluation substantial improvement little progress P PSPACE not collapsed; Nye 2508.14831 withdrawn exact O sqrt t no residual polylog proof incorrect one sided structure dependencies; Pich Santhanam anticheckers conditional; Rosko 2511.14665 truth table decides only from outside language structural claim withdrawn relativizes; Henzinger catalytic space matching vectors tradeoff family parameter pairs not merged cost)',
        'simulation third term joins two states neither state itself DTIME t subset DSPACE sqrt t log t not time is space overheads exchange rate bits actions different units summing named error lossy many to one non invertible relativizes hierarchy keeps ordered reversers simulation equality conversion factor authored one resource summing costs outside language truth table',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; withdrawn claims and conditional implications filters',
        'a resource-conversion result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Adjunction two sides originals (nLab adjunction pair 1 morphisms dual generalisation equivalence adjoint need not invertible left inverse below right inverse above; nLab adjoint functor L adjoint R D C hom D Lc d iso hom C c Rd natural both variables archetypical duality; nLab Galois connection posets order reversing f g a le g f a b le f g b equivalence fixed points adjoint equivalence; nLab fixed point adjunction best approximation non existent inverse equivalence subcategories may empty maximally non idempotent; SEP category theory Grp Set not isomorphic U no inverse fundamental relationship X UF X equivalence special case adjunction; Fong Spivak seven sketches Galois connection relaxed isomorphism preorder iso example; Truth factors 2404.14470 factorization three isomorphic versions relation function Galois connection axis bipoles refl corefl closure interior different composites; Galois closure spaces Ore)',
        'two independently defined sides each own order composition only across never within no object identified states never bond directly which state bonded part term unit counit third thing in hom categories not object nor functor equivalence only fixed point special case reversers equivalence merging seniority orientation one sided authorship both triangle identities',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; category analogies filters',
        'an adjunction-two-sides result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i
        assert chr(39) not in f, 'embedded apostrophe in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'padding/bounded-arithmetic/fixed-point-towers/effective-theories: a seal generates the next stratum by handing down its method as a head start re-derived at a new bound, growth rate is the loss, scaling alone transfers nothing, no top; conditional A only under NC1/feasible anticheckers'
new = 'padding/bounded-arithmetic/fixed-point-towers/effective-theories: a seal generates the next stratum by handing down its method as a head start re-derived at a new bound, growth rate is the loss, scaling alone transfers nothing, no top; + relativity-metric/dimensional-analysis/resource-conversion/adjunction-two-sides: two states never bond directly, it is not space-time but space a structure time, a structure bonded to space differs from one bonded to time, no rank; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 162: two states never bond — a structure must sit between (30 Nov 2026)
User correction: Fig 13's minimum set determines how the space-time question works. Four differing rooms all close negative.
 - Relativity: the metric is a two-slot structure composing across a space-state and a time-state; proper time
   and spatial distance are different projections; spacetime-as-one-substance is the reverser.
 - Dimensional analysis: space and time quantities are incommensurable; c converts units without making kinds
   identical; c=1 hides the structure and makes a member redundant.
 - Resource conversion: DTIME(t) subset DSPACE(sqrt(t log t)) is a third-term relation, not an equality; bits and
   actions are different units; summing them is the named error.
 - Adjunction: two independently defined sides related by unit/counit that live in neither; equivalence is only
   the fixed-point special case.
Derived: compositions cross the two kinds, never within one; a structure mediates; no rank. Reversers named;
none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 162 CLOSED with four WATSON-derived two-kinds rooms (relativity metric / dimensional analysis / resource conversion / adjunction):
  - RELATIVITY: Fig 13 :74-76 governs. The metric is a (0,2) tensor taking two vectors — a structure composing across
    a space-state and a time-state, itself neither. Proper time (timelike) and spatial distance (spacelike) are
    different projections; the split is a choice, not intrinsic. MacLaurin: the same tensor gives different lengths
    depending on which state it is bonded to. Reversers spacetime as a single substance erasing the two kinds, an
    interval that decides what it measures, a metric authored from a frame it relates (blocked by general covariance).
  - DIMENSIONAL ANALYSIS: a space quantity (m) and a time quantity (s) are incommensurable, so homogeneity forbids
    adding or equating them directly. c, exact at 299792458 m/s, is the mediating structure — a conversion factor
    that changes the unit, not the quantity, constrained from both sides. Reversers c=1 declaring the kinds identical
    (dimensions must still be tracked), a factor authored from one side, and dimensional agreement mistaken for
    physical identity ("adjacency is not duration").
  - RESOURCE CONVERSION: the canonical chain DTIME(f) subset DSPACE(f) subset NSPACE(f) subset DTIME(2^{O(f)}) is a
    series of structures joining time and space states, never bonds or equalities. Williams's TIME[t] subset
    SPACE[sqrt(t log t)] is a third-term simulator, with sqrt and log as the exchange rate — "a little progress,"
    not P=PSPACE. The withdrawn Nye exact-O(sqrt t) claim shows the reverser of an authored conversion factor.
    Bits and actions are different units; summing them is Fig 12 :130's named error.
  - ADJUNCTION: two independently defined sides each keep their own order; L adjoint R relates them by a natural
    isomorphism of hom-sets, identifying no object. Unit eta and counit epsilon are a third thing living in neither
    side. Galois inequalities have identical standing (neither senior). Equivalence arises only when unit/counit
    are isomorphisms on fixed-point subcategories that may be empty. Reversers equivalence-merging, seniority
    orientation, one-sided authorship (loses the counit).
MAP UPDATE: the two-kinds rule is now drawn in panel 1d (state / structure / state), with spectrum, gradient and
network as the three structures; panel 1 sidebar gained EXP vs PSPACE open, EXP vs NEXP open and the EH analogue;
1c Stratum B notes PH, coNP, PP, #P, BPP, NC, P/poly. No P=NP or P!=NP claim.
Derived: compositions cross the two kinds, never within one; two states never bond directly; no member is senior.
No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or
crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
