from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a graph-reachability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Conservative and definitional extensions originals (SEP proof theory proof theoretic ordinal |T| reducibility equivalence preserve same Pi0_2 sentences; SEP Godel interpretability preserves consistency for any A unprovable in F there are other systems where A provable take A as axiom; SEP definitions conservativeness criterion any formula of L provable in L+ provable in L should not establish new things about moon by mere stipulation definiens must not contain defined term or free variables other than definiendum elimination use criterion normal form; SEP set theory consistency undecidability always relative model preserving; arXiv 2607.27387 extension types 2LTT conservative over HoTT definable no new axioms postulated axioms become theorems; arXiv 2605.04452 CLFI definitional extension Full Inability primitive elimination translation soundness completeness conservativity over Coalition Logic expressive power and PSPACE complexity preserved; arXiv 2605.13102 infinitesimals conservative extension of ZF epistemologically safe)',
        'conservative extension is minted term that does not author old verdict round trip L to L+ to L has zero gap on L sentences positive gap is signature of definition authoring old verdict; guards anything to explain gap mass in old language can build it definitional normal form no defined term no stray free variables is new novelty of handle not theorem; product not checklist; reversers strength inflation smuggled as definition new Pi0_2 theorem or raised ordinal definitional abuse unproved existence uniqueness',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; feasible anticheckers conditional and input oblivious',
        'a conservative-extension result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Minimum description length and model selection originals (Wikipedia MDL L(D) min over H of L(H)+L(D|H) H achieving minimum best explanation two part code ideal Kolmogorov minimum cannot be computed; Kolmogorov complexity no program can compute K invariance theorem up to additive constant relative to universal machine; Solomonoff language chosen prior to data to avoid post hoc fallacy computability and completeness mutually exclusive any complete theory uncomputable shorter descriptions larger prior credence; Rissanen 1978 Modeling by shortest data description Automatica 14 465 471 two part code; Nannen arXiv 1005.2364 two part cost eq18 lambda_s(alpha) min negative log p(s|mp)+K(mp) eq21 Rissanen criterion min negative log p(s|m_k)+k log sqrt n new parameter must buy more than k log sqrt n eq19 randomness deficiency beta_s alpha equals hs alpha plus alpha minus K(s) equals lambda_s alpha minus K(s) residual above incompressible floor polynomial fitting every training point overfitting; Grunwald Roos arXiv 1908.08484 MDL revisited universal distribution total mass one good fit on some z implies worse fit on others prevents overfitting class containing p(z^n)=1 gives F gamma 1 severe overfitting adding distributions raises comp(M,v); AIC 2k minus 2 ln Lhat BIC k ln n minus 2 ln Lhat larger penalty n greater than 7)',
        'mint license strict codelength inequality admit H iff old best description costs more than L(H)+L(D|H) stating term plus remaining unexplained costs less than before vacuous and one occasion terms fail same inequality; gap is residual negative log p(s|m) and randomness deficiency beta excess above incompressible floor large and compressible means residual shrinks when term added; reversers language relativity K only up to constant reference machine must be precommitted incomputability of K no theorem prover certifies shortest program post hoc redescription fakes saving',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; all complexity statements conditional filters',
        'an MDL result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Complexity canon minted primitives originals (Cook Levin SAT verifier certificate any assignment verified polynomial time every NP problem reduces to SAT log space suffices BGS oracle A with NP^A not subset subexponential T^A so P^A not equal NP^A; Karp Lipton SAT poly circuits implies PH=Sigma2 proof no such circuits would imply P not equal NP NP subset BPP implies PH=BPP; circuit complexity P/poly almost all Boolean functions need Theta(2^n/n) Shannon 1949 no explicit superlinear lower bound natural proofs barrier; interactive proofs GMR completeness soundness verifier error rounds Shamir IP=PSPACE Babai Fortnow Lund MIP=NEXPTIME; polynomial hierarchy Sigma_i+1 = NP^Sigma_i P=NP iff P=PH collapse to level k properness open; Pich Santhanam TR23-199 if S1_2 proves concrete function in E hard approximate subexponential circuits and EF not p bounded then P not equal NP feasible anticheckers S1_2 proves p time function generates anticheckers for SAT conditional; hardness magnification Chen Hirahara Oliveira Pich Rajgopal Santhanam reduces EXP not in NC1 to lower bound natural Q weak model questions open; algebrization Aaronson Wigderson oracle extension pair A A tilde PostBPE lower bounds still barrier Chen Hu Ren 2025)',
        'each primitive closed gap at stated cost verifier cert one witness plus poly checker reducibility one SAT universal representative circuit advice nonuniform interactive proof changed verifier class hierarchy collapse cost; four premises jointly request one ordinary term explicit NP-verifiable set A over SAT truth tables from S1_2 proved p time generator adaptive ell gap realized EF bridge discharged until minted implications conditional; hardness to antichecker proved antichecker to explicit A and A to Boolean separation requested not delivered; reversers one occasion perfect BGS oracle pairs algebrization pairs class changing P/poly advice IP verifier Karp Lipton collapse non crossing relativization algebrization natural proofs locality',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap realized unconditionally; no Boolean crossing; premises are unpaid costs not receipts',
        'a canon-minting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Concept formation and word learning originals (cross situational word learning focused review referential ambiguity only exists if single situation considered across many time points distributed statistics allow correct mappings participants never receive feedback whether selected correct referent; fast mapping young children forget all but first guess no better than chance after wrong initial hypothesis propose but verify; young readers above chance spellings meanings even when not accurately decoded target once novel word attached from sparse exposure; bilingual toddlers N400 semantic integration coupled with vocabulary spurt mass admission of terms; TRESTLE arXiv 2410.10588 hierarchical categorization tree predicts missing attribute values cluster examples conceptually meaningful groups binding structural insertion predicts can be partially matched by novel structures; scientific concepts birth arXiv 2509.10740 typing rules concept distinction property preservation concept change composition over existing concepts; combinatorial creativity arXiv 2509.21043 abstraction bottleneck blending inventive homogeneity one in five invented concepts reuses another model properties; Pich Santhanam feasible anticheckers assumption conditional)',
        'preference becomes ordinary term by written claim about what answer looks like bound into library predicts accrues residual enumerable ranks by persistent flat residual target for refusal fifth gap kind admission to composition; binding buys residual to check against ground refusal target composition; settled by ground necessary but usable composable separate condition; reversers unbound preference invisible to correction can refuse outcome not belief empty concept no ground sticky first guess meaning fixed by inventor desire inventive homogeneity settled but unusable',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; feasible anticheckers conditional premise not produced set A',
        'a concept-formation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'web not spine, inward-outward crossing, record grows reach falls, depth looks like absence; conditional A only under NC1/feasible anticheckers;'
new = 'web not spine, inward-outward crossing, record grows reach falls, depth looks like absence; + conservative-extension/MDL/canon-minting/concept-formation; inward track: gap measures what frame cannot hold, mint the requested feasible antichecker A; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 119: the inward track, gap measurement and minting (WATSON derived) (2026-11-29)
User instruction: proceed on the compression hypothesis — run the inward track instead of importing
more closures. Fig 5 mint pipeline, Fig 4 :31-37 and Fig 8 :29-31 govern. Four differing rooms all
close negative.
 - Conservative extension: a conservative mint has zero round-trip gap on the old language; a
   positive gap is the signature of a definition that authored the old verdict. Reversers strength
   inflation and definitional abuse.
 - MDL: the mint license is a strict codelength inequality (Rissanen) against an ideal K that cannot
   be computed or certified; language must be precommitted. Reversers overfitting, vacuous term,
   post-hoc redescription.
 - Canon minting: each primitive closed a gap at a cost; the four premises jointly request ONE term —
   an explicit NP-verifiable antichecker set A from an S1_2-proved generator, EF bridge discharged.
 - Concept formation: binding a preference into an ordinary term lets it accrue residual and be
   refused; the same binding makes a wrong first guess sticky. Settled is necessary but not usable.
Derived: the gap measures what the Boolean frame cannot hold; the requested term is not a new axiom
but a checkable object. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 119 CLOSED with four WATSON-derived inward-track minting rooms (conservative extension / MDL / canon minting / concept formation):
  - CONSERVATIVE EXTENSION: a conservative mint has ZERO round-trip gap on old-language sentences,
    so a positive gap is exactly the signature of a definition that authored the old verdict (SEP
    Definitions: every L-formula provable in L+ was already provable in L). Fig 5 guards map to
    definitional normal form (no defined term, no stray free variables). Worked instances paid the
    MDL bargain: extension types conservative over HoTT; Full Inability modality preserves PSPACE
    complexity. Reversers strength inflation smuggled as definition (new Pi0_2 theorem or raised
    proof-theoretic ordinal) and definitional abuse.
  - MDL: admit H iff L(H)+L(D|H) beats the old best (Rissanen 1978); each parameter must buy more
    than k log sqrt(n) bits. Gap is the residual -log p(s|m), canonically randomness deficiency
    beta_s(alpha)=lambda_s(alpha)-K(s). Reversers: vacuous term, one-occasion term, language-relativity
    (K up to an additive constant; language precommitted to avoid post-hoc fallacy), and incomputability
    of K — the mint license is relative to an uncertifiable ideal, so every mint is provisional.
  - CANON MINTING: verifier/certificate, Cook-Levin reducibility, circuit advice, interactive proofs,
    hierarchy collapse, relativization/algebrization, anticheckers each closed a gap at a stated cost.
    The four premises jointly request ONE ordinary term: an explicit NP-verifiable set A over SAT truth
    tables output by an S1_2-proved polynomial-time generator, with adaptive ell-gap realized and EF
    bridge discharged. hardness -> antichecker is proved; antichecker -> explicit A and A -> Boolean
    separation are requested, not delivered. Reversers one-occasion-perfect oracle pairs, class-changing
    terms (P/poly, IP, PH collapse), non-crossing barriers.
  - CONCEPT FORMATION: a preference becomes a refusable ordinary term by being written down, bound,
    predicting, accruing residual and entering enumeration/ranking by persistent-flat residual. Same
    binding makes a wrong first guess sticky, so ground check and refusal operator stay mandatory.
    Settled by ground is necessary but not sufficient; a term must be composable over. Reversers
    unbound preference invisible to correction, empty concept, inventor-fixed meaning, settled-but-unusable.
Derived under the compression hypothesis: the gap measures what the Boolean frame cannot hold, and
the requested object is a checkable term, not a new axiom. No source constructs an explicit NP-verifiable
antichecker set A over SAT truth tables, realizes the ell-gap unconditionally, or crosses to Boolean P
vs NP. Reversers named; none fired. Circle unchanged: one composition, eight rules, four open premises,
no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
