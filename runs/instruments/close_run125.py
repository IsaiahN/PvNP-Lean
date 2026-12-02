from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a Neptune-prediction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Approximate similarity search originals (Indyk Motwani approximate nearest neighbor ToC v008a014 space polynomial n d query sublinear n; LSH survey arXiv 2102.08942 sublinear query probabilistic accuracy Gionis Indyk Motwani collisions maximized not minimized bucket cooccurrence effect overlap; Charikar hyperplane scheme approximated NP complete max cut approximation filter; Johnson Lindenstrauss nearly preserved distances (1-eps) norm u-v less than norm f(u)-f(v) less than (1+eps) norm u-v; curse of dimensionality min max distance indiscernible; MinHash versus SimHash collision probability function of resemblance versus cosine metric relative; residual quantization and bilayer product quantization index layer where to look compressed code layer what is matched)',
        'travelling object is compressed signature not name or source LSH bucket JL projection PQ short code receiving frame only may hold it candidate never certificate two layer architecture splits where to look from effect term matched; reversers collisions false match probability separation metric relative surface similarity MinHash SimHash dimension curse contrast collapse signature encoding answer breaches Fig 10 :52',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; max cut approximation analogue filter',
        'a similarity-search result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Graph and subgraph matching originals (Babai arXiv 1512.03547 GI string isomorphism coset intersection quasipolynomial exp((log n)^O(1)) Johnson graphs only obstruction to canonical partitioning; subgraph isomorphism NP complete Cook 1971 Garey Johnson GT48 Ullmann 1976 clique reduction fixed H polynomial bounded expansion hosts linear; graph edit distance arXiv 1904.08934 NP hard invariant convex sets spectrum degree sequence closure invariant bound asymmetric GED_LB(G1,G2;C_G1) differs from GED_LB(G2,G1;C_G2) tightest hull intractable unless P=NP; arXiv 1709.10305 uniform cost c(p_i)=1 label substitution costs author what counts as difference; NetworkX VF2 default semantic feasibility always True semantics subclassed optional subgraph monomorphism induced subgraph different vocabularies same act; deformable graph matching CVPR 2013 factorizes affinity local structure versus pairwise affinity spectral doubly stochastic relaxations; VLDB GED heuristics LSAPE LP upper lower bounds approximation GI hard; ECCC TR20-135 GI distance adjacency edit fraction gamma1 gamma2 tolerant promise bridged by earth mover distance different currency #P hard)',
        'same closure isomorphism relabeling returns source under new name cannot carry residual different ground; crossing needs relational effect level matching under explicit lossy transform reversers same closure copy finder authored currency GED costs NetworkX semantic default renaming as answer; complexity classifications filters NP complete quasipolynomial edit cost additive gamma gap not ell gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Cook many one reduction via cliques only SAT contact',
        'a graph-matching result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Analogical structure mapping originals (Gentner 1983 structure mapping framework not number shared features but relationship twice as great interconnecting system more likely imported MORE MASSIVE THAN preserved HOTTER THAN not; SEP analogy systematicity depends solely syntax not content greater systematicity neither necessary nor sufficient no short cut via syntax purpose guides selection McKay microbes more systematic weaker inference Norton no universal schema; arXiv 2605.01359 minimal cognitive grid one to one parallel connectivity systematicity inferential projection invariance broken prompt variability distractor SCAR false friends; arXiv 2611.29986 second order isomorphism agreement in arrangement of moves mean cosine 0.07 permutation null near 0.30 shared endpoint; ARCANA 2610.29271 far analogy unique grid ground truth few shot underdetermined; visiPAM Nature 2023 edge relational plus node object constraints zero shot no well defined mapping far categories; Pich Santhanam A truth table assignments conditional; SEP metaphor power from massively unlike subject matters)',
        'real match one to one parallel connected systematic second order isomorphism survives reframing projects novel checkable residual literal similarity rename of same thing; reversers surface similarity false friend Gentner hotter than one shot underdetermination desire driven mapping more systematic weaker inference uncheckable match; Fig 13 :35-37 agreement from shared underlying fact carries no information; agent true flag for Pich Santhanam A DOWNGRADED filter conditional feasible anticheckers EF not p bounded',
        'DOWNGRADED agent true flag A with NP verifiable assignments conditional on S1_2 feasible anticheckers and EF not p bounded; no ell-gap realized unconditionally; no Boolean crossing',
        'an analogy-mapping result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Information retrieval and query document matching originals (DPR arXiv 2004.04906 retriever R(q,C) to C_F filter set k much less than C bad guy matched villain SQuAD questions written after seeing passage high lexical overlap gives BM25 advantage answer first leakage; vocabulary problem CACM 1987 two people favor same term probability less than 0.20 single designer word 80 to 90 percent failure; LSA JASIS 1990 SVD latent space effect bridge access retrieval look up multiple meanings false friend; BM25 probabilistic relevance framework relevance hidden not observable ranking estimate descending probability relevance feedback blind feedback; BM25 reproducibility study one name eight scoring variants no significant differences false friend; query expansion survey 2509.07794 vocabulary mismatch local PRF highly susceptible topic drift shoes; generalized pseudo relevance feedback 2510.25488 top documents relevant assumption introduces misleading content drift from true intent; TF-IDF BM25 exact KL divergences 2609.14016 same score reassigned meanings arbitrary events; METHOD 11 term map antichecker leads not solution)',
        'query crosses vocabularies only recast as effect sought dense dual encoder LSA latent space top k is filter set candidates not answer relevance hidden estimate; reversers answer first leakage SQuAD shared vocabulary false friends less than 0.20 eight BM25 variants ranking mistaken verdict relevance feedback reauthoring query around first result topic drift antichecker existence versus explicit construction',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; IR scores and rankings filters not witnesses',
        'an information-retrieval result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = '+ super-resolution/null/screening/Neptune: proto-instrument is an operation on an already-registered failing residual, not a new description; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 true flag downgraded to filter);'
new = '+ super-resolution/null/screening/Neptune: proto-instrument is an operation on an already-registered failing residual, not a new description; + similarity/graph/analogy/retrieval: match by effect signature and second-order isomorphism returning candidates, never names; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 125: matching algorithm / shape for the proto-instrument (WATSON derived) (2026-11-29)
Question in effect terms: how a characterised residual gets matched to a frame that may hold what it
lacks. Fig 8 :30, Fig 6 :133-137 and Fig 10 :52 govern. Four differing rooms all close negative; one
agent true flag is downgraded.
 - Similarity search: match by compressed effect signature (LSH bucket, JL projection, PQ code);
   candidates, never certificates; reversers collisions, metric relativity, dimension curse.
 - Graph matching: copy-finders return the source under a new name; cross-closure matching needs a
   lossy effect transform; GED bound is asymmetric because it depends on which closure supplies the invariant.
 - Analogy: real match is a systematic second-order isomorphism projecting a checkable residual;
   false friends and desire-driven mapping are reversers. Agent true flag on Pich-Santhanam downgraded.
 - Retrieval: query-to-document match is a filter set, not an answer; answer-first leakage, false
   friends, ranking-as-verdict and relevance-feedback drift are reversers.
Derived: matching travels a shape in effect terms, returns candidate frames, and must be cleared by an
independent check; it never returns the source or a verdict. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 125 CLOSED with four WATSON-derived matching rooms (similarity search / graph matching / analogy / retrieval):
  - SIMILARITY SEARCH: the travelling object is a compressed signature — LSH bucket, Johnson-Lindenstrauss
    low-distortion projection, PQ short code — never a name or source; the receiving frame only MAY hold
    it. JL effect content is (1-eps)||u-v|| <= ||f(u)-f(v)|| <= (1+eps)||u-v||. Reversers collisions (maximised,
    probabilistic), metric relativity (MinHash vs SimHash), dimension curse (contrast collapse), signature
    encoding the answer.
  - GRAPH MATCHING: Babai GI and subgraph isomorphism return the source under a new name, so a copy-finder
    cannot carry a residual into a different ground (Fig 10 :67-68). Cross-closure matching needs a lossy
    effect transform. GED lower bound is asymmetric (depends on which closure supplies the invariant);
    NetworkX semantic feasibility defaults True and is subclassed; ECCC TR20-135 gamma1<gamma2 GI-distance
    gap bridged to EMD is an additive gap, not the ell-gap.
  - ANALOGY: a real match is a one-to-one, parallel-connected, systematic second-order isomorphism that
    survives reframing and projects a novel checkable residual; literal similarity is a rename. Cowley et al.
    show agreement lies in arrangement of moves (mean cosine 0.07) with permutation null near 0.30 from shared
    endpoints — agreement from a shared fact carries no information. Reversers surface similarity, one-shot
    underdetermination, desire-driven mapping, uncheckable match.
    FLAG DOWNGRADE: agent returned constructs_set_A=true for Pich-Santhanam's A with NP-verifiable
    assignments; conditional on S1_2 feasible anticheckers and EF not p-bounded. Downgraded to FILTER
    under Fig 9 :60 and reverser_flag_notice.md.
  - RETRIEVAL: a query crosses vocabularies only when recast as the effect sought (DPR bad guy->villain,
    LSA latent space); top-k is a filter set, not an answer, and relevance is hidden/estimated. Reversers
    answer-first leakage (SQuAD), false friends (term agreement <0.20, eight BM25 variants, antichecker
    existence vs explicit construction), ranking mistaken for verdict, relevance feedback re-authoring the
    query around the first result (topic drift).
Derived: matching travels a shape in effect terms, returns candidate frames rather than names, and must be
cleared by an independent check; it never returns the source or a verdict. No source constructs an explicit
NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap unconditionally, or crosses to
Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
