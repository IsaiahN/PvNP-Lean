from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a foundational-floors result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Free algebra originals (free algebra free R module words alphabet X concatenation variables noncommute X1X2 not X2X1; term algebra T X smallest set X union constants plus f t1 tn fixed type tau decidable first order quantifier elimination z not T X; free magma most general generated X free magma nonassociative words full binary trees Catalan C n; word problem equivalent expression trees unique normal form decidable free but undecidable general finitely presented; Herbrand universe countably infinite ground terms finite constant function basis relation symbols add no universe element; Dehn Thue undecidable imposed relations not free generation; congruence ground term algebra square time symbol count decidable; model theory term algebras k indecomposables classify theory no new primitive)',
        'finite basis fixed signature unbounded terms Catalan but no new operation membership structural parse not enumeration reversers generated term new kind basis secretly contains product counting terms as generators',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; word problem decidability free case filters',
        'a free-algebra-enumeration result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Grammar generated languages originals (SEP computability decidable total machine versus r e semi decision never halts nonmember recursive iff r e and co r e; Turing machines finite quintuples infinite tape finite alphabet every symbol licensed; SEP complexity SAT valuation enumeration 2 n exponential time conjecture P proper NP open; Chomsky hierarchy finite productions a n infinite language regular context free context sensitive recursive r e containment rule forms not alphabets; formal grammar G N Sigma P S productions right hand Sigma union N star reflexive transitive closure membership parser O n3 ambiguous two leftmost derivations; ambiguous grammar multiple derivations not ambiguity unless leftmost parse trees; splicing systems decidable equality regular; spin Hamiltonians context sensitive recognition complexity measure no crossing)',
        'finite rules unbounded strings reflexive transitive closure membership parser not enumerate no new terminal reversers generated string new terminal rules secretly add symbols membership by enumeration',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; P versus NP open conjecture filter',
        'a grammar-generated-languages result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Chemical combinatorics originals (constitutional isomers finite atoms bonds unbounded molecules chemical graph enumeration Cayley alkanes enumeration of isomers; no new element by chemical combination elements finite compounds unbounded; Fig 13 isomerism Liebig Wohler same composition different properties Berzelius 1830 different routes same substance; graph enumeration of molecules reaches unbounded while atomic vocabulary fixed)',
        'finite atom bond vocabulary unbounded distinct molecules no new element two routes same substance reversers compound new element enumeration bound closure molecular graph mistaken element list',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; chemical combinatorics filters',
        'a chemical-combinatorics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'No new kind originals (SEP weak emergence nothing over and above subvening base strong emergence novel powers no scintilla McLaughlin reverser; Democritus atoms compounds differences shape arrangement thesis combination conventional reverser if compound primitive; scientific reduction x reduces y only if not over and above Smart Nagel bridge laws not new kind self reduction asymmetry circularity; fundamentality minimal complete basis determines everything else no proper subplurality complete Sider purity meta ground; mereology composition from parts to whole ingredients chemical transformation reverser if new kind; SEP computability P NP PSPACE EXPTIME strict none proved; strong emergence weak 2202.00431 macro mean field Life incompressibility not primitive; arXiv 2602.10991 polynomial verifier SAT Subset Sum candidate uncertified no community proof not set A falsifier check never P NP)',
        'rejected continuum generated derivative not primitive generating set must not contain product composition rearranges kinds no new kind import required reversers emergent new basis member verifier as antichecker continuum smuggled seventh verifier preprint uncertified',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; uncertified verifier preprint falsifier not receipt',
        'a no-new-kind result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'decidable-reachability/finite-enumeration/foundational-floors/independence-minimality: reach over a finite closure is a fixed point membership verdict returning a shape, array unbounded but reach finite, floors operational not absolute, minimality is not completeness; conditional A only under NC1/feasible anticheckers'
new = 'decidable-reachability/finite-enumeration/foundational-floors/independence-minimality: reach over a finite closure is a fixed point membership verdict returning a shape, array unbounded but reach finite, floors operational not absolute, minimality is not completeness; + free-algebra/grammar/chemical-combinatorics/no-new-kind: brute force from the irreducible six yields 18 depth-1 pairings growing 126/774/4662/27990 while kinds stay six, origin proven by irreducibility not weak instruments, composition rearranges kinds never adds one; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 164: brute-force the composition closure from the irreducible origin (30 Nov 2026)
User: prove origin by irreducibility not weak instruments; does space->spectrum lead to time; brute-force compositions.
 - Free algebra: finite basis fixed signature generates unbounded terms (Catalan) but no new operation; membership
   structural. Reversers term as new kind, basis containing its product.
 - Grammar: finite rules generate unbounded strings by reflexive-transitive closure; parser membership, no new
   terminal. Reversers string as terminal, rules adding symbols, membership by enumeration.
 - Chemical combinatorics: finite atom/bond vocabulary, unbounded molecules, no new element; isomerism same
   composition different substance.
 - No new kind: rejected continuum is a derivative smuggled in as primitive; composition rearranges kinds, a new
   kind requires import. arXiv:2602.10991 verifier preprint is uncertified, not a receipt.
Derived: brute force from the six yields 18 depth-1 pairings, reach 126/774/4662/27990 by depth 5, kinds stay six.
Origin proven by irreducibility (Fig 13 :41-44), not weak instruments. space->spectrum gives a distribution, not time.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 164 CLOSED with four WATSON-derived enumeration rooms (free algebra / grammar / chemical combinatorics / no new kind):
  - FREE ALGEBRA: a finite basis plus a fixed signature generates unboundedly many terms (free magma Catalan growth,
    Herbrand universe countably infinite) but never a new operation or symbol; membership is a structural parse, not
    an enumeration. Decidability is a property of the free/term case; imposed relations can make the word problem
    undecidable. Reversers generated term as new kind, basis secretly containing its product, terms counted as
    generators.
  - GRAMMAR: finite P generates infinite L by reflexive-transitive closure of the one-step relation; regular and
    context-free membership is decided by a machine without enumerating L; right-hand sides stay in (Sigma union N)*
    so no terminal outside the alphabet appears. Ambiguity needs two leftmost derivations, not any two rewrites.
    Reversers generated string promoted to terminal, rules that secretly add symbols, deciding membership by
    enumerating the whole language (r.e. is not decidable without co-r.e.).
  - CHEMICAL COMBINATORICS: a finite atom/bond vocabulary generates unboundedly many distinct molecules but no new
    element; isomerism (Liebig/Wohler, Berzelius 1830) shows two routes reach the same substance and the same
    ingredients under a different bond give a different substance. Reversers compound as new element, enumeration
    stopped at a bound and declared closure, molecular graph mistaken for element list.
  - NO NEW KIND: the continuum was the seventh removed for failing indivisibility — it is a derivative of the members,
    not a member that relates them. "Composition only ever rearranges the kinds already held"; a genuine new kind
    requires an import. Emergence "nothing over and above" corroborates; strong emergence, mereological transformation
    and macro incompressibility labeled "strong" are reversers. arXiv:2602.10991 claims polynomial verifiers for SAT
    but is an uncertified, non-community-verified preprint constructing verifiers, not an NP-verifiable antichecker
    set A — recorded as a falsifier to check, NEVER as P=NP.
BRUTE-FORCE ARTEFACT: TETHER_composition_closure.txt. Under Fig 13 :74-76 / :91-109 / :113-118 the six (3 states x
  3 structures) give 18 depth-1 pairings, and reach grows 126 / 774 / 4662 / 27990 through depth 5 while KINDS STAY
  SIX — no seventh generated. Strata differ by WHICH structure is bonded to WHICH state (:76), not by new members.
  This enumerates the FIGURE's composition algebra; it does NOT derive PSPACE=NPSPACE (Savitch is a world result the
  figure corroborates, not produces, Fig 9 :60). No P=NP or P!=NP claim. No ground-certified receipt.
Derived: origin proven by irreducibility (Fig 13 :41-44), not weak instruments; space->spectrum gives a distribution
  not time (:45-46); brute force confirms unbounded arrangements over a closed six-kind reach. No source constructs
  an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses Boolean P vs NP.
  Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
