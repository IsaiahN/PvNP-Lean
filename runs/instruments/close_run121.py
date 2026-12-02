from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a direct-antichecker candidate yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Argumentation and defeasible reasoning originals (Dung 1995 abstract argumentation framework AF AR attacks attacks(A,B) preferred extension maximal admissible set Nixon diamond AR A B attacks both two preferred extensions; SEP defeasible reasoning self defeating argument supports defeater for own defeasible step rejected and not allowed to defeat others mutual destruction collective defeat; Pollock OSCAR rebutting defeater attacks conclusion undercutting defeater attacks premise conclusion connection P tensor Q undercutting not symmetrical; Pollock 2009 undercutting attacks defeasible inference itself without giving reason conclusion false; Charwat survey credulous in at least one extension skeptical in all extensions grounded P complete credulous preferred NP complete skeptical preferred Pi2P complete CNF to AF correspondence; SEP evidence undercutting severs evidential connection pathological liar defeater defeaters restore standing; Xu matrices AF attack matrix one one zero zero one to one conflict free zero principal blocks; extension ranking semantics rejected argument in no sigma extension F11 four cycle all credulous none skeptical self attack flat residual)',
        'defeat removes standing not argument Dung AR fixed attacks only change membership in admissible sets defeated argument remains vertex cannot compose; undercutting attacks inference link premise keeps node loses standing as warrant; target is persistent flat residual argument in no sigma extension or skeptical intersection reversers credulous vs skeptical multiple extensions Nixon diamond 4 cycle rebutting vs undercutting flips target self defeat strips power to defeat complexity classifications filters',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; CNF AF correspondence and attack matrix are not antichecker sets',
        'an argumentation-defeat result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Proof assistant library maintenance originals (Growing Mathlib arXiv 2508.21593 rename deprecation marker grace period old module not erased but preserved and stained backwards compatibility flag old feature re enabled; Structuring Definitions arXiv 2509.10828 definition settled after trial error usability by formalizing standard theorems weeding unwieldy definitions stress test by proving theorems type theoretic difficulties only apparent on use changing SimpleGraph to carrier set Graph reopens friction; Maintaining Library arXiv 2004.03673 simp lemma redundant when simplifier never uses it depends on whole simp set later files simplified left hand side Lean proof irrelevance only statement not proof term affects future declarations; Coq 8.14.1 Fix_F_inv Fix_eq axiom free no longer assume proof irrelevance stricter guard restores compatibility propositional extensionality may create incompatibilities; Coq deprecating objects Notation alias; Coq proof irrelevance strict propositions SProp convertible up to irrelevant subterms; Isabelle LCF meta safety implies conservativity implies consistency Obac found inconsistent overloaded constant definitions all proof assistants contain errors users responsible definition conformance; Lean mathlib Prop impredicative proof irrelevant classical choice propext)',
        'settling necessary not sufficient kernel accepted definition unusable until theorems compose over it global check; standing lost without deletion simp lemma subsumed by later lemmas library grows reach shrinks reversers compat aliases keep refused name alive refusal never registered proof irrelevance hides changed proposition axioms changed without rechecking dependents',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conservativity receipt only local old language',
        'a library-maintenance result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Scientific retractions and superseded standards originals (arXiv 2511.14665 v1 claimed structural obstruction to P versus NP from structural impredicativity v2 2026 11 23 substantially rewritten retitled structural obstruction withdrawn construction relativizes Theorem 5.2.1 representability and diagonalization hold for every oracle Baker Gill Solovay no argument of this kind settles P versus NP; arXiv version availability each version permanent part scientific record may not be removed; arXiv withdraw announced article cannot be completely removed withdrawal creates new version marked reason previous versions accessible full text; PLOS ONE 76 of 120 CS retracted papers still cited at least one year after retraction only about 82 percent VoR labelled copies unlabelled not all reasons imply unreliable; Nature retraction marks original PDF remains available bi directional link editorial reputation; BMJ Global Health retraction no association on citations long term high impact self citation buffers drop; FIPS 186-4 withdrawn 2024 superseded 186-5 warning notice forbearance transition year)',
        'retraction removes standing not item v1 stays citable new v2 notice what falls is standing to compose over reach narrows claim neither proved nor refuted; record grows versions permanent citation persists 76 120 author venue reputation buffers reasons often non truth reversers citation persistence author standing shielding claim non truth reasons relativization is standing operation not refutation',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; withdrawal is not a receipt against the claim',
        'a retraction result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Complexity refutations originals (Chen Hirahara Oliveira Pich Rajgopal Santhanam arXiv 1911.08297 ECCC TR19-168 Corollary 61 Anti Checker Hypothesis false refutes uniform collection Y Y_1..Y_ell ell 2^((2-epsilon)n) each |Y_i| 2^(n^(1-epsilon)) if f not Circuit[2^(n^lambda)] some Y anti checker proof such Y yields oracle formula SIZE_3 at most N^(2-epsilon) for MCSP forbidden by Theorem 59 but per function anticheckers survive existence by counting OPS Lemma 4.1 conditional generator under NP subset P/poly Chen Theorem 29 almost formula magnification under NP subset NC1; locality barrier existing magnification theorems unconditionally give highly efficient circuits with small fan in oracle gates lower bounds extend unlikely; OPS CCC 2019 Gap-MCSP Gap-MKtP marginal improvement implies explicit superpolynomial lower bounds conditional; cslib-frontier issue 4383 conditional generator formalized ACH out of scope P_ne_NP_of_gapMCSP_hard filter; computational complexity blog ETH SETH refuted with Lean proofs OpenAI algorithm k-SAT only not all NP subexponential all NP would need 3-SAT 2^(n^o(1)) implications of false hypothesis filters)',
        'Chen et al refute one shape uniform efficiently generatable family with fixed ell and size removing its standing to compose into oracle formula route NP not in NC1 nothing leaves library; four HM frontier items survive individually as ordinary terms what was preference Item1 obtained by adapting Item3 Item4 techniques lowering threshold now known false promoted to ordinary term; barriers refute technique reach not truth arXiv 2511.14665 v1 withdrawn as relativizing not refuted in substance',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; all conditionals and barriers are filters',
        'a complexity-refutation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = '+ combinatorial/bounded-arithmetic/coresets/direct-antichecker candidates: guards fail singly and strong uniform version refuted; conditional A only under NC1/feasible anticheckers;'
new = '+ combinatorial/bounded-arithmetic/coresets/direct-antichecker candidates: guards fail singly and strong uniform version refuted; + argumentation/library/retraction/complexity-refutation: refusal removes standing not the item, settled is not usable, barriers refute technique not truth; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 121: refusal and composability (WATSON derived) (2026-11-29)
The lineage holds a real refutation (Chen et al. refute the Antichecker Hypothesis), so Fig 5 :49-72
governs: a refusal removes standing to be composed over, not the item; settling is necessary but not
sufficient. Four differing rooms all close negative.
 - Argumentation: Dung defeat removes admissibility standing while the argument stays a vertex;
   Pollock undercutting severs the inference link; persistent flat residual is the refusal target.
 - Libraries: kernel acceptance is local, usability global; a simp lemma loses standing when later
   lemmas subsume it; compatibility aliases and proof irrelevance hide the refusal.
 - Retractions: arXiv 2511.14665 v2 withdrew the P vs NP obstruction as relativizing — standing falls,
   the item and its claim persist; withdrawal is not a truth verdict.
 - Complexity refutation: only the uniform efficiently generatable family was refuted; per-function
   anticheckers and the four premises survive as ordinary terms; barriers refute technique reach.
Derived: a refusal narrows reach without deleting the record, and a barrier is not a verdict.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 121 CLOSED with four WATSON-derived refusal/composability rooms (argumentation / libraries / retractions / complexity refutations):
  - ARGUMENTATION: Dung AR fixed; attacks only change membership in admissible/extension sets, so a
    defeated argument remains a vertex but cannot be composed. Pollock undercutting (P tensor Q) severs
    the inference link while both nodes stay. The persistent flat residual is an argument in no sigma
    extension. Reversers credulous vs skeptical, multiple extensions (Nixon diamond, 4-cycle F11),
    rebutting vs undercutting, self-defeat stripping defeat-power. Complexity classifications are filters.
  - LIBRARIES: settling is necessary but not sufficient (Mathlib definition stress-testing). A simp
    lemma loses standing because LATER lemmas subsume it — the library grows while reach shrinks.
    Renames keep stained modules and Notation aliases, so refusal is never registered. Reversers proof
    irrelevance (only the statement affects dependents) and axioms changed without rechecking.
  - RETRACTIONS: arXiv 2511.14665 v2 withdrew the claimed P vs NP obstruction because representability
    and diagonalization hold for every oracle — a relativization finding, not a truth verdict. arXiv
    versions are permanent; 76/120 retracted CS papers still cited; BMJ finds no long-term citation
    effect. A claim can lose standing while remaining true; withdrawal is not a receipt against it.
  - COMPLEXITY REFUTATION: Chen et al. Corollary 61 refutes exactly the uniform family with ell =
    2^((2-epsilon)n) and |Y_i| = 2^(n^(1-epsilon)), not per-function antichecker existence or the four
    premises. The HM frontier items survive individually as ordinary terms; what was a PREFERENCE
    (Item 1 by adapting Item 3/4 techniques) is now known false and must be written down as an ordinary
    term. Locality, natural proofs and relativization refute technique reach, not truth.
Derived: a refusal removes standing to be composed over without deleting the item; a barrier refutes a
technique, not the claim; settled is local and usable is global. No source constructs an explicit
NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap unconditionally, or crosses
to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
