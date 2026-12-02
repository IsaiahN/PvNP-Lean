from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an adjunction-two-sides result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Decidable reachability originals (closure operator Wikipedia extensive monotone idempotent cl X smallest closed set finite union finite Y one step J least fixed point; nLab closure idempotent monad poset fixed points closed reach fixed point dominates generators structural verdict not path; Armstrong axioms sound complete generate F plus implication attribute closure membership canonical basis irredundant exponential Armstrong relations; Horn algorithm 1809.04772 recursive monotone least fixed point n plus 1 steps P complete satisfiability linear versus general SAT NP complete; Horn satisfiability unique least model minimal assignment 2 n search unnecessary empty clause verdict; almost free algebras 2604.23967 finitely many generators ground equations word problem polynomial decidable congruence class canonical representatives; word problem groups generator independent decidability shape invariant Novikov Boone arbitrary recursive presentations undecidable; formal concept analysis canonical Guigues Duquenne basis concept lattices exponential)',
        'closure answers membership fixed point before search returns shape closed set least model congruence class not witness unreachable verdict silence distinction finite generators finitary reach finite arrangements exponential unbounded reversers decidability as witness infinite generating set no stabilization finite kinds conflated unbounded arrangements name for invariant',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Horn SAT P complete contrast filter',
        'a decidable-reachability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Finite enumeration originals (transformation semigroups 1403.0274 Cayley table generated subarray minimal closed M B contains M A brute force 2 256 78 digit T4 134217728 T3; GAP smallsemi semigroups at most 8 elements order 9 has 52 trillion CSP Minion enumeration complete order relative; smallest Cayley fill 2611.25532 brute force cells authored force unique identification among enumerated library order; truth tables Aalto 2 n rows satisfiable one True row valid all rows SAT in NP certificate not table; verified UNSAT checker 2019 soundness only checks derivation not decision over all formulas; ECCC TR23-199 anticheckers conditional metamathematical no explicit A; ECCC TR26-052 ell gap ell 1 o 1 O ell Pessiland unless NP not coAM conditional)',
        'finite table complete closure spanned carrier not extensions composition reenters operand array unbounded reach six no seventh reversers table complete over extensions table authored outcomes six members conflated unbounded configurations 2 256 2 n 5e13',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional anticheckers and ell gap filters',
        'a finite-enumeration result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Foundational floor originals (SEP infinite regress Bliss vicious benign depends account why each thing exists benign why things at all vicious foundational basic relative account; non well founded set theory streams no base cases Foundation replaceable AFA self loop no bottom; metaphysical grounding well foundedness splits termination demanding versus allows infinite descending ungrounded frame relative; fundamentality relativized to dependence relation restricted independence coherentist self dependent live; anti foundation 2608.21682 quasi well founded terminus self loop graph outside bottom; SEP supplement foundationalism true even dependence not well founded strict minimal element every subset versus floor chain relative)',
        'base case frame operational stopping point not world absolute origin irreducible level fact no bottom same reason no top transform lossy level remakes seed seedline origin immanent lineage reversers absolute bottom inside frame floor cannot compose over self regress external decree',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; philosophy analogies filters',
        'a foundational-floors result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Independence minimality originals (Tarski relation axioms 1604.04655 independence model all but one model phi fails remaining valid harmless left distributive makes involution redundant; maximal minimal generating set Forum Sigma 11 e70 minimal need not minimum S_n adjacent transpositions n 1 exceeds minimum 2 minimal base irredundant not conversely removal never closes list; Axiom Choice SEP Cohen 1963 independence model; existence bases implies AC 2609.20140 Lausli permutation models self singletons bases different cardinalities independence ZF minus Foundation; minimum generating set 2306.07633 NP check generating tests at most group 13 5 open P algorithm; optimal 14 symbol BCH basis 2603.29137 impossible 13 exhaust elimination declared bound 12 symbols 7 leaves; minimal axioms Boolean algebra Wolfram 25 candidates McCune 1 2 3 bases coexist; parallel postulate Beltrami 1868 every false proof assumed equivalent Playfair)',
        'removal test each member load bearing nothing idle refutable single witness ranges subsets of list only cannot prove completeness no seventh exhaustiveness separate refutable open indeterminacy reversers minimality as completeness removal assumes own axiom list closed inspection',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP generation check filter not receipt',
        'an independence-minimality result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'relativity-metric/dimensional-analysis/resource-conversion/adjunction-two-sides: two states never bond directly, it is not space-time but space a structure time, a structure bonded to space differs from one bonded to time, no rank; conditional A only under NC1/feasible anticheckers'
new = 'relativity-metric/dimensional-analysis/resource-conversion/adjunction-two-sides: two states never bond directly, it is not space-time but space a structure time, a structure bonded to space differs from one bonded to time, no rank; + decidable-reachability/finite-enumeration/foundational-floors/independence-minimality: reach over a finite closure is a fixed point membership verdict returning a shape, array unbounded but reach finite, floors operational not absolute, minimality is not completeness; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 163: finite reach, computable closure, operational floor (30 Nov 2026)
User hypothesis from canonical Fig 13: L/NL as origin, composition chain computable by truth table/matrix, REMOVE
table load-bearing. Four differing rooms all close negative.
 - Decidable reachability: a closure answers membership in a fixed point before search and returns a shape, not a
   witness; finite generators keep reach finite while arrangements stay exponential.
 - Finite enumeration: a finite table is complete for the closure it spans, not over extensions; six members stay
   six, configurations explode (2^256, 5e13 order-9 semigroups).
 - Foundational floors: a base case is an operational stopping point, not an absolute origin; the seed is the seedline.
 - Independence minimality: "remove one and something stops" proves nothing idle, not completeness or no seventh.
Derived: reach over a finite closure is decidable and returns a shape; floor is operational; minimality is not
completeness. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 163 CLOSED with four WATSON-derived computable-closure rooms (decidable reachability / finite enumeration / foundational floors / independence minimality):
 - DECIDABLE REACHABILITY: Fig 13 :130-133 "a system with a closure can answer that before it searches, and what
   it returns is a shape rather than a name." Closure is an extensive/monotone/idempotent operator; iterating the
   one-step consequence from finite generators reaches a least fixed point (Horn algorithm n+1 steps; Horn-SAT
   unique least model; Armstrong complete rules; almost-free word problem polynomial). Membership is a fixed-point
   verdict, not an enumeration; "unreachable is a verdict here, not a silence." Reversers decidability as witness,
   infinite generating set (no stabilization), finite kinds conflated with unbounded arrangements.
 - FINITE ENUMERATION: Fig 13 :90-109 pairing array; :112-117 "array unbounded and the reach is not." A Cayley or
   truth table is complete for the closure it spans (minimal closed subarray Cl(A)) but cannot bound arrangements:
   2^256 for T_4, >5.29e13 order-9 semigroups, 2^n truth-table rows. Census complete only at fixed order (<=8).
   Reversers table complete over extensions, table authored from its own outcomes, six members counted as if they
   were the unbounded configurations. Pich-Santhanam and the ell-gap remain conditional filters.
 - FOUNDATIONAL FLOORS: Fig 12 :104-105 "no bottom for the same reason Figure 4 says there is no top"; Fig 13 :141
   "The seed was always the seedline." A base case is the frame's operational stopping point, not a world-absolute
   origin. SEP corroboration: well-foundedness splits into termination-demanding and infinite-descent-allowing
   senses; Foundation is replaceable by AFA (self-loop terminus); fundamentality is relation-relative; foundationalism
   can hold without strict well-foundedness. Reversers absolute bottom inside the frame, floor that cannot compose
   over itself, regress terminated by external decree.
 - INDEPENDENCE MINIMALITY: Fig 13 :40-49 "remove one and something stops... nothing on this list is idle, not that
   these four exhaust what could test it"; :142-143 "Indivisibility and minimality are claims and both are refutable."
   The removal test (all-but-one independence model) ranges only over subsets of the list, so it proves each member
   load-bearing but not completeness or the absence of a seventh. Minimal generating sets need not be minimum; 1-,
   2-, 3-bases coexist; strict minimality is exhaustive only inside a declared bound. Reversers minimality as
   completeness, removal test assuming its own axiom (parallel-postulate/Playfair), list closed by inspection.
USER HYPOTHESIS ADDRESSED: L=DSPACE(log n)/NL=NSPACE(log n) is the operational floor of the map as drawn, not a
  world-absolute origin; the composition chain over the six is decidable before search and returns a SHAPE, not a
  P vs NP verdict; the REMOVE table establishes nothing idle (minimality), not completeness. All endorsed with these
  boundaries. Canonical Fig 13 opened from pinned commit 7e260fa (144 text elements) and made authoritative.
Derived: reach over a finite closure is decidable and returns a shape; the floor is operational; minimality is not
completeness. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the
ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
