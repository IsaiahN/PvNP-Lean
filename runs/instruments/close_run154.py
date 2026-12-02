from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a coarse-graining result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Chemical isomerism originals (Berzelius coined isomerism 1830; Liebig silver fulminate 1826 Wohler silver cyanate 1827 same AgCNO composition 77.23 percent silver oxide quiet burn versus detonation; urea CO NH2 2 versus ammonium cyanate NH4 CNO same formula different properties; Wikipedia isomer structural constitutional bonds differ stereoisomer spatial positions differ; structural isomer cyanate O C N minus versus fulminate C N O same atoms different connectivity structural identity one to one atom pairing preserving bond type; chemical structure Kekule Couper Butlerov 1858 history structure forced into notation Couper first structure diagrams Butlerov structure valency order; stereoisomerism same constitution different 3D orientation second arrangement layer; Rutgers CLDF demonstration; complexity 1701.01717 algebraic natural proofs barrier conditional succinct hitting sets; 2203.14379 constructive separation refuter output requirement not receipt)',
        'same ingredient multiset different typed bond different substance arrangement is substance bond carries missing half formula only recipe records half chemistry forced structure notation reversers formula complete description isomer assigned fitting observed properties filter handing verdict one arrangement bond costs nothing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional barriers and refuters filters',
        'a chemical-isomerism result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Molecular graph originals (Morgan 1965 CAS unique machine description uniquely ordered list node symbols value atomic symbol and its attachment bonding line value bond connectivity value finite family unique selected convention; Weininger 1989 CANGEN unique SMILES molecule graph nodes atoms edges bonds atom canonically ordered labeled no perfect invariant set known per structure set invariants devised; Daylight 2011 molecule graph nodes atoms edges bonds bond properties single double triple aromatic plus ring closure directionality chirality canonical labeling independent representation history CCO COC C=C C-C distinct; Daylight fingerprints molecular formula screen certified not in presence probabilistic Tanimoto Tversky not necessarily true metrics; Morris 2112.09992 WL graph canonization Morgan unique identifiers up to isomorphism connectivity value without labels discards values loses information CFI non isomorphic Gk Hk not distinguished k FWL; WL kernels 2011 color histogram identical either isomorphic or algorithm cannot determine non isomorphic; ECFP 2010 circular fingerprints atom bond environments use tailored optimized different uses; Hansch Fujita 1964 QSAR activity correlated structural substituent descriptors fitted correlation filter)',
        'atom multiset formula ingredient only ethanol dimethyl ether C2H6O missing half edge label Morgan line value bond Daylight bond alphabet drop labels WL CFI merge non isomorphic graphs edge information counterfactual choice among attachable pairs log number available bonds reversers ingredient only fingerprint absence certified presence probable canonicalization tuned indexed set corpus relative similarity promoted identity',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; NP complete substructure search and CFI filters',
        'a molecular-graph result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'AST operator originals (grammar based binary tree compression 1304.7392 tree transformed context free grammar reconstructed grammar encoded binary code prices tree grammar structure productions not leaf multiset; vocabulary size cs 0701047 count distinct nonterminals excess length code analog algorithmic mutual information operator set cost logarithmic; grammar code representation 2503.05507 discern subtle code differences reduce semantic errors minor variations; ACD term rewriting cs 0608016 associative commutative distributive typed property internal operator not leaf multiset commutative bond many ordered spellings one term; modular AC congruence 2111.04793 interpreted symbols associativity commutativity identity cancellativity group properties live in function symbol operands do not determine typed relation; Kolmogorov optimality 2506.16180 cost relative chosen programming language size one no choice no chargeable information cannot express alternative bonds; incompressibility truth 2511.21738 circuits descriptions truth tables gates wires typed relations exponential circuit lower bound no antichecker; conditional EF anticheckers 2312.08163)',
        'AST leaves plus internal nodes operator typed relation absent leaf multiset same leaves different nodes different programs bag of tokens prices residue as whole program reverser symmetric AC bond k operands k factorial spellings one term sequence code overcharges log k factorial bond undercharges operator set size one log 1 zero no alternative bonds operator costs log vocabulary',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; EF anticheckers conditional and exponential circuit bound filters',
        'an AST-operator result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Syntax dependency originals (Coecke 1003.4394 compositional distributional meaning transitive verb function inputs subject V object W outputs sentence S cannot exchange words without altering meaning Boolean semiring truth valued Montague not SAT; Kartsaklis 2014 commutativity problem bag of words equates dog bites man man bites dog repair dog subj bites man obj role labels missing half; Le Mikolov 2014 bag of words lose ordering ignore semantics distinct sentences share representation; dependency syntax universal dependencies changing dog bites man to man bites dog changes subject object words same neither POS nor morphology records which noun subject dependency analysis makes grammatical relationship explicit; semantic role labeling agent goal result relative predicate same noun phrase agent theme recipient depending bond; anagram letter order 2013 identical letter multiset different order lexical identity open bigrams cannot code order; Yale constitutional isomers C6H14 five hexanes same molecular weight 86 unique boiling points; good enough processing 2024 garden path plausible readings not licensed grammar mixed evidence)',
        'token multiset identical typed nsubj dobj arcs carry which noun biter bitten verb typed function V cross W to S constituents of meaning not annotations bag drops typed bond records half dependency and SRL and anagram witnesses reversers bag of words full meaning parse fitted very sentence word overlap identity',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Boolean semiring truth valued semantics filters',
        'a syntax-dependency result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'round trip gamma-after-alpha gap measures what the coarser description cannot hold, not truth, zero only by no coarsening or fitted reconstruction; conditional A only under NC1/feasible anticheckers'
new = 'round trip gamma-after-alpha gap measures what the coarser description cannot hold, not truth, zero only by no coarsening or fitted reconstruction; + isomerism/molecular-graph/AST-operator/syntax-dependency: the typed bond is information the operands do not carry, the arrangement is the substance, bond is priced log in the bond vocabulary; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 154: the bond carries what the operands do not (30 Nov 2026)
Fig 12 :46-49/:94-102 mined: the typed relation between operands is not recoverable from them, the
arrangement is the substance, and a bond costs what it could have been (log in the bond vocabulary).
Four differing rooms all close negative.
 - Chemical isomerism: AgCNO fulminate vs cyanate — same composition, different bond, explosion vs quiet
   burn; Berzelius 1830; structure forced into notation.
 - Molecular graphs: the atom multiset is ingredient-only (C2H6O ethanol or dimethyl ether); the edge label
   is the missing half; dropping it lets WL/CFI merge non-isomorphic graphs.
 - AST operators: the internal node is a typed relation absent from the leaf multiset; symmetric bonds give
   k! spellings and one term (log k! overcharge), an operator set of size one has log 1 = 0 and no choice.
 - Syntax: bag-of-words collapses dog bites man with man bites dog; a labeled dependency arc carries what
   the token set does not; anagrams are the letter-level witness.
Derived: identity lives in the typed bond and arrangement, not the ingredient multiset, and the bond is priced
by the choices it forecloses. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 154 CLOSED with four WATSON-derived bond-and-arrangement rooms (chemical isomerism / molecular graphs / AST operators / syntax dependency):
  - CHEMICAL ISOMERISM: the canonical original — Liebig's silver fulminate and Wohler's silver cyanate share
    AgCNO / 77.23 percent silver oxide, but different bonds give detonation vs quiet burn (1826-1827; Berzelius
    coined isomerism 1830). Urea and ammonium cyanate repeat it. Structural identity is a one-to-one atom pairing
    preserving bond type, not equality of ingredient sets; stereoisomerism adds a second arrangement layer.
    Reversers formula as a complete description, isomer assigned by fitting observed properties (a filter handing
    a verdict), and a bond that costs nothing because only one arrangement is admitted.
  - MOLECULAR GRAPHS: the molecular formula is an ingredient list (C2H6O = ethanol C-C-O or dimethyl ether C-O-C);
    the missing half is the edge label — Morgan's "line value (bond)", Daylight's single/double/triple/aromatic plus
    ring-closure, directional and chiral marks, CANGEN's canonical ordering of edges. Dropping edge labels lets
    WL/CFI provably merge non-isomorphic graphs. Reversers ingredient-only fingerprint (absence-certified, presence
    merely probable), canonicalization tuned to the indexed set ("unique" is corpus-relative), and fingerprint
    similarity (Tanimoto/Tversky) promoted to identity.
  - AST OPERATORS: an AST is leaves plus internal nodes; the operator is a typed relation absent from the leaf
    multiset, so two ASTs with the same tokens are different programs. Grammar codes price the structure/nonterminals.
    Under a symmetric or AC bond k operands have k! spellings and one term, so a sequence code overcharges by log2(k!)
    while a bond term undercharges; an operator set of size one has log2(1)=0 and cannot express alternative bonds.
    Reversers bag-of-tokens priced as a full program, operator set of size one, symmetric operator charged as ordered.
  - SYNTAX: dog bites man and man bites dog share the token multiset; the labeled nsubj/dobj arcs carry which noun
    is agent and which theme. The transitive verb is a typed function V x W -> S, so roles are constituents of meaning,
    not annotations. Dependency syntax, semantic role labeling and anagram psycholinguistics corroborate; compositional
    distributional semantics supplies the mechanism. Reversers bag-of-words as full meaning, a parse fitted to the very
    sentence it interprets, and word overlap as identity.
Derived: identity lives in the typed bond and arrangement, not the ingredient multiset, and the bond is priced by the
choices it forecloses. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes
the ell-gap, or crosses to Boolean P vs NP. The Boolean semiring in compositional semantics is truth-valued Montague,
not SAT; the EF antichecker and circuit-bound items are conditional filters. Reversers named; none fired as receipts.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
