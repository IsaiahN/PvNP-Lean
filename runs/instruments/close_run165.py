from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a no-new-kind result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Algebraic closure originals (subalgebra intersection all subalgebras containing C least closed set constants extension; graphs defined algebras intersection subalgebras generated subset closed operations E A constants imported signature; closure operator one step operator least fixed point finitary; geometric stability acl finitary pregeometry exchange; definable algebraic closure dcl subset acl finite orbit Aut M A no new sort; Scanlon acl witness finite formula brings out already held; variations closure operators fixed structures cardinality bounds no crossing)',
        'generated subalgebra intersection closed sets containing generators term values signature only foreign kind no term produces it reversers term foreign symbol signature secretly contains target acl new kinds',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; acl filters',
        'an algebraic-closure result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Vocabulary incommensurability originals (SEP model theory signature K primitives symbols nonlogical constants structure B signature unrelated definable formulas; first order model theory new predicate R explicit definability Beth converse Padoa failure implicit; interpretation model theory surjection N n onto M definable preimages signature relations bi interpretable equivalence; incommensurability Feyerabend main concepts neither define nor relate Kuhn Aristotelian ineffable enriched Newtonian vocabulary no overlap; intertheory physics bridge laws Nagel inhomogeneous reduction supplement empirical hypotheses not definable; conservative extension definitions abbreviations no new theorems; CCC 2026 antichecker Condition 2 assumed ell circuit exponent filter)',
        'signature generating stock every term terminates K foreign primitive new generator not compound interpretation import new domain translation not derivation bridge law import reversers defined term new primitive translation smuggles target expressiveness identity',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; CCC conditional filters',
        'a vocabulary-incommensurability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Translational incommensurability originals (Kuhn lexical holism change one part changes all no encompassing taxonomy no overlap; incommensurability Feyerabend main concepts neither defined nor related deductively disjoint effability new statements only after new lexicon replacement not supplement; Quine gavagai proxy function underdetermined translation indeterminacy holism; Wittgenstein family resemblance language games translating one game PI 23; Davidson interpretation underdetermined full behavioural evidence charity; Feyerabend same observation incompatible statements conditions concept formation forbid; paraglorious revolution K n embedding old labels manufactured containment Hume Dumpty reals not conservative extension rationals; concept alignment shared labels not shared concepts)',
        'lexicon closure foreign kind not recombination no single taxonomy both new lexicon required reversers silent installation proxy function containment renaming paraglorious relabelling generated term new kind undebited import',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Tractatus truth tables logical not SAT filters',
        'a translational-incommensurability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Formal system imports originals (SEP definitions conservativeness any L formula provable L plus provable L eliminability provably equivalent translation back strong semantic every interpretation expands; conservative extension no new old language theorems every model expands; extension by definition new symbol defining axiom eliminated psi star abbreviation not primitive; mechanisation HOL 2101.03807 definitions abbreviate no new facts independent symbols keep interpretation; SEP model theory primitives signature interpretation translation existing primitives new primitive import; interpretation logic T interprets S finite extension by definitions bridge axiom nonconservative import; Pich Santhanam anticheckers assumption EF not p bounded; efficient adversaries 2611.37552 conditional separates canonical pair EF not Boolean)',
        'conservative definition abbreviation wall unmoved no debit genuine import new primitive closure differs frame gains access world gains none imported debited independence reversers definition as primitive bridge axiom smuggling import no debit',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional and EF filters',
        'a formal-system-imports result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
s = s[:ins] + ',' + NL + NL.join(lines) + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'free-algebra/grammar/chemical-combinatorics/no-new-kind: brute force from the irreducible six yields 18 depth-1 pairings growing 126/774/4662/27990 while kinds stay six, origin proven by irreducibility not weak instruments, composition rearranges kinds never adds one; conditional A only under NC1/feasible anticheckers'
new = 'free-algebra/grammar/chemical-combinatorics/no-new-kind: brute force from the irreducible six yields 18 depth-1 pairings growing 126/774/4662/27990 while kinds stay six, origin proven by irreducibility not weak instruments, composition rearranges kinds never adds one; + algebraic-closure/vocabulary-incommensurability/translational-incommensurability/formal-system-imports: no composition of the six recreates any ledger or spine term (checked), foreign kind requires import debited against independence, definitions are abbreviations not primitives; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 165: a closed reach cannot generate another frame's terms (30 Nov 2026)
User: can any of 27,990 compositions recreate the ledger or spine? Checked: NONE do; atoms stay the six.
 - Algebraic closure: generated subalgebra contains only signature-term values; foreign kind has no term.
 - Vocabulary incommensurability: primitives are the generating stock; interpretation imports a domain, not a primitive.
 - Translational incommensurability: a foreign kind needs a new lexicon (bilingual), not recombination; renaming smuggles.
 - Formal-system imports: conservative/definitional extension is an abbreviation; genuine import adds a primitive, debited.
Derived: closed reach cannot generate foreign terms; only an import moves the wall, debited against independence.
Reversers named; none fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 165 CLOSED with four WATSON-derived closure-vs-import rooms (algebraic closure / vocabulary incommensurability / translational incommensurability / formal system imports):
  - ALGEBRAIC CLOSURE: the generated subalgebra is the intersection of all closed sets containing the generators,
    equivalently the values of terms in the signature operations. An element whose kind/sort is not in the signature
    has no term that produces it. Constants and extensions are imports by signature, not composition products; acl
    is a finitary closure operator on a fixed universe, selecting already-present elements, never a new sort.
    Reversers term with a foreign symbol, signature secretly containing its target, acl producing new kinds.
  - VOCABULARY: a signature K is the generating stock of primitives; every term of L(K) terminates in K, so composition
    cannot add a foreign primitive. Interpretation builds a structure with unrelated signature via a new domain and
    a uniform translation back — an import, not a generation. Beth/Padoa: a new symbol is admissible only if already
    fixed by an L-formula; definitional extensions are conservative. Physics bridge laws are substantive hypotheses,
    imports, not derivations. Reversers defined term as new primitive, smuggled target vocabulary, expressiveness
    mistaken for identity of vocabularies.
  - TRANSLATIONAL: Kuhn local holism and no-overlap mean a rival's kind cannot be recombined from held kinds; no single
    taxonomy contains both; "new statements become possible only after the new lexicon, replacement not supplement."
    Quine's proxy function shows a close paraphrase silently installs a primitive; Wittgenstein family resemblance has
    no essence recoverable by composition; Aberdein's paraglorious embedding relabels new terms with old names to
    manufacture containment. Reversers silent installation, containment-by-renaming, generated term as new kind.
  - FORMAL IMPORTS: a definitional extension is conservative and eliminable (psi* translates back), so it is an
    abbreviation, wall unmoved, no independence debit. A genuine import adds a primitive from a frame whose closure
    differs; the world gains no atom, the frame gains access, and the import is debited against that frame's
    independence (Fig 6 :23-25). Reversers definition dressed as primitive, bridge axiom smuggling target vocabulary,
    import with no debit.
USER QUESTION ANSWERED: no composition of the six recreates any ledger term or spine label (check_compositions_v2.py:
  atoms of all 27,990 compositions = exactly the six; word-boundary matches for P/NP/PSPACE/etc = none). Strong reading:
  the classes are machine classes of a different signature, so no term of the six produces them — a new kind requires
  an import (Fig 13 :112, :115-118). Weak reading (label strings) was almost definitional and was flagged as such.
Derived: closed reach cannot generate foreign terms; only an import moves the wall, and it is debited against
  independence. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the
  ell-gap, or crosses Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
  eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
