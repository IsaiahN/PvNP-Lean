from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a layered-architecture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Sheaf gluing and local to global obstruction originals (nLab sheaf presheaf is sheaf if value on object given by compatible values on any covering unique element s with A(p_i)(s) equals s_i gluing axiom equalizer condition; Cech cohomology algorithm over coverings and all nonempty finite intersections abelian sheaf cohomology; descent labels local regions inverse image restriction descent datum pair f star u xi; obstruction lift exists precisely if induced B structure c(f) trivializable in B cohomology class is obstruction outside A frame; Rosiak sheaf theory through examples arXiv 2012.08669 system of translations binding various data together permitting transit between partial data when faced with obstructions revise basic assumptions structure of data or manner of assigning data; Schmid applied sheaf multi agent arXiv 2504.17700 first arrow injective identity kernel second equals image first gluing second arrow need not be surjective pairwise compatible on triple overlaps with no realizing local sections obstruction to finding local sections realizing overlap data t_ij)',
        'each patch is a frame with its own selection constraint restriction maps are crossings gluing is horizontal translation of roles not ascent; obstruction class lives in overlap web invisible from inside single patch on every U_i a local section exists yet cocycle not coboundary so no global section depth and absence look identical; reach can fall refining cover changing coefficient sheaf passing Leray cover or sheafifying can drop H1 to zero; verifier is overlap cocycle outside slice any patch grades frame cannot own its own obstruction',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; two claimed P not equal NP proofs downgraded as filters JAIGP explicitly disclaims Boolean verdict over Set topos relative conditionals only arXiv 2510.17829 asserts H1 SAT nonzero without certified set A',
        'a sheaf-gluing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Belief revision and nonmonotonic reasoning originals (SEP logic of belief revision expansion K plus p adds nothing removed revision K*p adds p and removes sentences to keep consistent K*p equals K contraction not p plus p beliefs with lowest entrenchment most readily given up Levi identity; Doyle truth maintenance systems IJCAI 77 recording justifications recomputing in out on new information lack of belief in some fact as justification allows hypothetical assumptions dependency directed backtracking; Doyle IJCAI 79 nogood node recorded and persists even after contradiction resolved by retraction inconsistency remembered; SEP nonmonotonic logic reasoners retain right to retract monotony if Sigma proves phi then Sigma union Sigma prime proves phi default extensions need not exist nor unique credulous vs skeptical; frame problem monotonicity of classical logic conclusions always increase makes open ended exceptions impossible; SEP paraconsistent consequence not explosive classical AGM fails Tanaka 2005 adaptive logics withdraw inferences when contradiction appears later; Eiter Gottlob counterfactual may become false when knowledge base augmented S proves p greater q Pi2 complete entailment PSPACE complete; Pfandler parameterized BR Pi2 complete FPT NP oracle iterative SAT procedure)',
        'record grows reach falls literal Fig 8 :42 46 expansion only adds revision selects remainders not annihilates archive TMS nogood remembered after resolution new refuting term refuses and removes nothing; monotony fails frame problem historical origin; selection constraint is entrenchment and selection function gamma give up lowest entrenchment dependency backtracking picks culprit among recorded assumptions; reversers multiple or absent extensions Nixon diamond failure cautious monotony inconsistency classical vs paraconsistent revision operator choice all change reach leaving record',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Pi2 PSPACE FPT NP and SAT oracle results are conditional filters not receipts',
        'a belief-revision result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Percolation and connectivity thresholds originals (Stauffer scaling fractals renormalisation group arXiv 0704.3848 site bond occupation threshold p_c finite vs infinite clusters order parameter P infinity susceptibility xi equals |p minus p_c| power minus nu finite size rounding xi cannot become infinite but order L even below p_c largest cluster grows logarithmically with L and can be described as infinite invalidating percolation threshold as onset; Newman complex networks centrality rank vs connectivity whether path exists component vertices reachable along edges in and out component giant component resilience; SOC sandpiles arXiv 2501.17376 drop density tau control variable tau t over L squared grows forever spanning avalanches order parameter dissipation reverser; Hiraoka Saramaki epidemics and percolation reachability two questions directed in component vs out component seed in in component gives major epidemic probability giant out component gives final size seeded message passing from cycles; contact tracing quarantine deletes links probability p app normal vs extended giant component degree heterogeneity vanishing threshold; feedback percolation p_n equals p plus f S_{n-1} negative feedback deactivates active links non monotonic absorbing S zero giant cannot re emerge label NP means non percolating phase not complexity class; Achlioptas 1-in-k SAT phase transition second order contradicting conjecture NP complete first order same universality as 2-SAT essentially percolation random directed graphs)',
        'reach is threshold existence not rank crossing occupied edge is change of role outside to inside giant component in to out component no grades of reachability; depth vs absence finite size scaling rounds transition xi cut off at L even below p_c largest cluster looks infinite depth is large finite cluster with large finite xi genuine absence is p below p_c no spanning cluster indistinguishable from inside; instruments opposed P infinity walk from random site vs R spanning exists epidemic size vs probability seeded cycles vs giant; record grows tau forever reach derived from current config falls when p below p_c feedback deactivates quarantine removes sandpile absorbing; selection constraint p or tau feedback makes selector reverse sign',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Achlioptas refuses complexity verdict from transition order NP in feedback is non percolating phase',
        'a percolation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Graph reachability and network science originals (Watts Strogatz small world highly clustered yet small characteristic path length six degrees a few shortcuts change reach without rank; Barabasi Albert scaling scale free power law two generic mechanisms growth and preferential attachment hubs degree asymmetry not hierarchy; Albert Jeong Barabasi error attack tolerance error tolerant but vulnerable to attack selection and removal of few nodes destroys connectivity; ECCC TR09-050 directed reachability given graph and s t is there directed path s to t NL complete directedness non symmetric u reaches v not v reaches u; ECCC TR06-035 descriptive complexity reachability cannot be described by single first order formula directed and undirected finite and infinite with fixed parameter definable at quantifier nesting depth log n bounded wall is depth not missing atoms; Georgiadis all pairs 2 reachability test constant time if path avoiding edge e or vertex w separating edges bridges articulation points witnesses whose removal makes reachable pair unreachable; Hepworth reachability homology reflexive transitive closure idempotent destroys information preorder not ranking minimal edge count or infinity if no path finite deep and absent both read not found; Datalog least fixed point minimal Herbrand model monotone grow only first order cannot define transitive closure negation stratified because record monotone derived reach need not be)',
        'reach is adjacency path existence in web not ascent distance characteristic path length over pairs diameter max over pairs SCC mutual reachability collapsed to DAG ordering of roles not rank; reachability relation idempotent reflexive transitive closure destroys information depth and absence indistinguishable from inside two opposed instruments inward representation adequate outward another frame holds it; record monotone grow only reachable derived and can fall edge removal vertex removal directedness hub dependence refutation addition; Datalog stratification because derived reach can retract',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ECCC TR09-050 NL complete and TR06-035 FO undefinability are filters not receipts',
        'a graph-reachability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'membrane loses information, parent ground names no child checker; conditional A only under NC1/feasible anticheckers;'
new = 'membrane loses information, parent ground names no child checker; + percolation/graph-reachability/sheaf-gluing/belief-revision; web not spine, inward-outward crossing, record grows reach falls, depth looks like absence; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 118: reachability in a web, not a spine (WATSON derived) (2026-11-29)
Rank language removed from run 117 per user correction (Fig 13 :4 governs: crossing is a change of
role, not a step upward). Four differing rooms instantiate reachability in a web; all close negative.
 - Percolation: reach is a threshold/path property; finite cluster looks infinite from inside;
   occupation p is the changing selection constraint; reach falls below p_c or under feedback.
 - Graph reachability: reach is directed path existence (NL-complete); transitive closure idempotent
   and lossy, a preorder not a ranking; depth and absence both read not found; reach falls on removal.
 - Sheaf gluing: each patch a frame with own selection constraint; obstruction lives in overlap web
   outside any single patch; reach falls when cover or coefficients change; two claimed P!=NP proofs
   downgraded as filters.
 - Belief revision: literal record-grows-reach-falls; entrenchment/selection function is constraint;
   reversers multiple extensions, nonmonotonicity, inconsistency, revision operator choice.
Derived: reach in a web is adjacency, nonmonotone against a monotone record, with depth and absence
indistinguishable from inside. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 118 CLOSED with four WATSON-derived web-reachability rooms (percolation / graph reachability / sheaf gluing / belief revision):
  - PERCOLATION: reach is threshold existence not rank (Fig 13 :4). Finite-size scaling rounds the
    transition, xi cut off at L, and even below p_c the largest cluster grows logarithmically and can
    be described as infinite — depth and genuine absence indistinguishable from inside (Fig 8 :27-31).
    Opposed instruments P_infinity vs spanning probability R, in-component vs out-component. Record
    tau = t/L^2 grows forever; reach derived from current config falls below p_c, under feedback
    deactivation, quarantine, or absorbing S=0. Selection constraint p or tau, dynamical in feedback.
  - GRAPH REACHABILITY: directed path existence, NL-complete (ECCC TR09-050). Transitive closure is
    idempotent, lossy, a preorder not a ranking; minimal edge count or infinity, so finite-deep and
    absent both read not found. FO undefinability with fixed-parameter definability at depth log n is
    depth not missing atoms (ECCC TR06-035). Reach falls on edge/vertex removal, bridges and articulation
    points, hub attack, directedness, refutation addition; Datalog monotone least fixed point needs
    stratified negation precisely because derived reach can retract.
  - SHEAF GLUING: each patch = frame + selection constraint; restriction maps are crossings, gluing is
    horizontal translation not ascent. Cech cocycle pairwise compatible on overlaps yet not a coboundary
    gives no global section while every patch has a local one — depth vs absence from inside. Obstruction
    class lives in B-cohomology outside the A-frame (Fig 10 :86): a frame cannot own its own obstruction.
    Reach falls when cover, coefficients or site change. Two claimed P!=NP proofs downgraded as filters:
    JAIGP disclaims any Boolean verdict over Set, arXiv:2510.17829 asserts H_1(SAT)!=0 with no certified A.
  - BELIEF REVISION: literal Fig 8 :42-46. AGM expansion adds, revision K*p=(K÷¬p)+p selects remainders
    without erasing archive; TMS nogood persisted after contradiction resolved (Doyle). Monotony fails;
    frame problem origin. Selection constraint = entrenchment / selection function gamma / dependency
    backtracking. Reversers multiple or absent extensions, failure of Cautious Monotony, classical vs
    paraconsistent inconsistency, revision operator choice. Pi2/PSPACE/FPT^NP/SAT-oracle results are
    conditional filters, not receipts.
Derived under the web correction: reach in a web is adjacency, nonmonotone against a monotone record,
with depth and absence indistinguishable from inside and the verifier outside the frame it grades. No
source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the
ell-gap unconditionally, or crosses to Boolean P vs NP. Reversers named; none fired. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
