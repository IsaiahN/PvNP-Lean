from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a delta-debugging result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Chemical isomerism originals (Wohler 1827 silver cyanate AgCNO identical elemental composition to Liebig silver fulminate previous year properties distinct bonding structures approximately O minus N plus C minus and O=C=N minus; Liebig 1826 Frankfurt independent reports cyanic fulminic acids improved Kaliapparat could weigh C H O more accurately both analyses valid disputed adjudicated accepting two valid analyses Berzelius 1830 isomer equal parts defined not number kind atoms but arrangement; silver fulminate SMILES C minus triple N plus O minus dot Ag plus weak Ag C contact explosive structure crystallography Britton Dunitz 1965 redetermination 1991; silver cyanate Ag bonded nitrogen O minus C triple N solid state N Ag N chains; structural chemistry constitution adjacency configuration 3D chirality coordinates theories Kekule Couper Butlerov from 1858 three decades later)',
        'same ingredient multiset Ag C N O different adjacency relation Ag C versus Ag N formula lossy projection of graph bond pattern constitution then configuration coordinates the unrecorded half no refinement of composition can separate need different measurement modality reversers formula as complete description connectivity derivable from composition proposed structure conjectural until crystallography',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; figure says this is not an analogy',
        'an isomerism result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Entity relationship and graph schema originals (Chen 1976 ER model more than one relationship set on given entity sets PROJECT WORKER PROJECT MANAGER PERCENTAGE OF TIME attribute of relationship neither employee nor project relational model may lose semantic information; Quillian 1967 semantic network recoding dictionary into network elements associations full meaning transitive closure links; Collins Loftus 1975 spreading activation links not undifferentiated must represent any relation between two concepts asymmetric criterialities; RDF 1.1 2014 node arc node directed triple predicate binary relation subject object entailment over graph triples; RDFS domain range subPropertyOf type orient edges yield new type facts properties described classes they apply; OWL 2 EL polynomial reasoning QL LogSpace AC0 RL polynomial rules profiles trade expressiveness cost; property graph CEUR 2018 schema S TN TE beta delta TN TN to SET TE several edge types one node pair rho ordered endpoints; PG Schema 2023 edgeType endpointType middleType endpointType typed directed bond first class)',
        'typed directed relation is choice recorded between operands swap bond substance changes nodes fixed inference edge side schema is relation vocabulary priced log2 bonds per edge 2.8 bits seven zero one; reversers unlabeled free edges entity only schema names state not route symmetry assumed where directed ontology predicate minted backward from entailment it must force MDL cost paid circularly',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; OWL profiles poly time LogSpace AC0 not separations',
        'a graph-schema result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Abstract syntax tree versus bag of words originals (Frege principle compositionality Partee meaning compound function of parts and way combined what remains removing lexical parts rules of composition; bag of words disregards word order syntax captures multiplicity man bites dog and dog bites man same representation any algorithm treat same; Mikolov 1310.4546 distributions indifferent word order cannot represent idiomatic Air plus Canada not Air Canada; syntactic ambiguity same word sequence different structures parse forest collection all parse trees; distributional semantics lexical meaning only part clause meaning compositional models add explicit semantic functions syntactically based rules; AST abstract structural content details grouping implicit unparse for compiler verification token bag cannot recover; Rice theorem all nontrivial semantic properties undecidable syntactic token identity cannot certify semantic identity program equivalence undecidable; Cook Levin SAT NP complete still unsolved A there is BGS oracle not antichecker)',
        'structure not recoverable from tokens token to structure many to one no inverse grammar authors structure from outside token record selecting among parses difference carried entirely bond composition rule unrecorded half; reversers BoW order as noise grammar authored structure two structures same multiset Rice undecidability',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; A in Cook Levin context BGS oracle not antichecker',
        'an AST-versus-bag result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Logical connectives and operator scope originals (Solver Paradox 2511.14665 v1 claimed structural obstruction v2 withdrawn relativizes truth table decides psi_v only from outside language written inside brute force injective recoding flips branch; three valued classical logic 2312.16035 which truth tables connectives coincide classical negation conjunction disjunction negation distinct one place scheme; non iterative modal logic 2006.05396 rank 1 all propositional variables in scope modal operator no nesting; bounded modal logic 2602.09462 modalities bounded names scopes quantification enables explicit scope dependencies cross stage persistence; temporal logic over reals cs 9910012 until since PSPACE complete non truth functional direction bearing; HyperLTL 1306.5678 path quantification connectives express information flow LTL cannot; intuitionistic epistemic 1406.1582 K A to not not A versus K A to A negation scope sensitive A or not A fails; answer set programming 1907.11467 explicit negation in front atoms not regular operator arity asymmetry; Fig 12 seven bonds six tests symmetry decides new thing log k overcharge sequence charge undercharge bond term)',
        'negation unary eighth operator not bond no second relatum seven typed bonds non interchangeable scope bond like typing operands invariant arrangement constituent truth table decides from outside only; reversers all connectives symmetric flatten scope connective authored from desired conclusion charging log k where bond symmetric undercharge where sequence two errors opposite directions',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; 2511.14665 v1 claim withdrawn v2 relativizes',
        'a connectives-scope result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'elimination compounds only after arrival, cuts must be ranked and reversible, a wrong cut speeds up by removing the answer; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'elimination compounds only after arrival, cuts must be ranked and reversible, a wrong cut speeds up by removing the answer; + isomerism/graph-schema/AST/connectives: the bond is the unrecorded half, same ingredients under different typed relations are different substances, arrangement priced by MDL; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 131: the bond — the unrecorded half of composition (WATSON derived) (2026-11-29)
Fig 12 mined for the first time: a recipe naming only ingredients has recorded half of itself; the
typed bond carries the difference. Four differing rooms all close negative.
 - Isomerism: AgCNO same composition, Ag-C vs Ag-N bond; the figure's own case, structure conjectural
   until crystallography 1965.
 - Graph schemas: typed directed relations are first-class (ER, RDF, property graphs); inference is
   edge-side; the relation vocabulary is priced (MDL on the relation).
 - AST vs bag-of-words: Frege's composition rule is the unrecorded half; token-to-structure many-to-one;
   Rice's theorem forbids semantic identity from token identity.
 - Connectives/scope: seven typed bonds, negation as unary eighth operator; scope is a bond-like typing;
   arXiv 2511.14665 v1's Boolean claim withdrawn in v2 as relativizing.
Derived: arrangement is the substance; the bond is not recoverable from operands and must be priced.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 131 CLOSED with four WATSON-derived bond rooms (isomerism / graph schema / AST vs bag / connectives):
  - ISOMERISM: silver fulminate and silver cyanate share AgCNO but differ in adjacency (Ag-C vs Ag-N);
    Berzelius's 1830 "isomer" = equal parts, encoding ingredients not bond. Structural theory arrived ~1858.
    Reversers formula as complete description, connectivity derived from composition, structure conjectural
    until crystallography (1965, redetermined 1991). The figure states this is not an analogy.
  - GRAPH SCHEMAS: Chen's ER model has multiple relationship sets on the same entity sets with attributes
    of the relation; RDF/RDFS and property graphs make typed directed edges first-class with edge-side
    entailment. Relation vocabulary is priced (log2(|bonds|) per edge, ~2.8 bits for seven). Reversers
    unlabeled edges, entity-only schema, symmetry assumed where directed, and a predicate minted backward
    from the entailment it must force (circular MDL payment).
  - AST VS BAG: Frege's composition rule is the unrecorded half; BoW merges "man bites dog" with "dog bites
    man"; Air+Canada is not Air Canada; parse forests show token-to-structure is many-to-one with no inverse;
    Rice's theorem makes program equivalence undecidable, so token identity cannot certify semantic identity.
  - CONNECTIVES: seven typed bonds, negation is the unary eighth operator and not a bond (ASP places it in
    front of atoms); modal/temporal/path scope is a bond-like typing of the arrangement; symmetry decides
    whether an arrangement is new; charging log(k!) where the bond is symmetric overcharges while the bond
    term undercharges where it is sequence — opposite errors. arXiv 2511.14665 v1's Boolean obstruction was
    withdrawn in v2 as relativizing.
Derived: the arrangement is the substance, the bond is not recoverable from operands, and it must be priced.
No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap,
or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
