from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
sep = 'a counterfactual-explanations result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Idempotent closure originals (nLab closure idempotent monad product map iso; Wikipedia cl cl X cl X determined closed sets smallest closed superset meet closed; Moore closure intersection closed sets generated equals B iff B Moore collection; SEP algebraic propositional logic Cn Cn X Cn X Tarski consequence derivations stay fixed point; implicational bases 1205.2881 canonical K E bases refine same closure NP complete optimization descriptions only; ordered direct basis 1110.5805 single iteration fixed point canonical basis not ordered direct; indexed specification algebra Zenodo 21766471 finite dependency obligations Horn clauses reach open; logicality Zenodo 20703221 closure reproduces admissibility own rules Godel non transfer)',
        'search inside closure stationary definitional cannot mint generator idempotence licences internal statements only not atoms outside reversers failure read structure secretly changing generating set closed local reach global no atom',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; basis optimization NP filter',
        'an idempotent-closure result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Metaframe limits originals (SEP Godel second consistency F not provable F relative one system not conclusive truth Rosser predicate different claim; SEP Tarski truth definition essentially stronger metalanguage liar; Calude Chaitin constant M no proof H x m m M but not every high H unprovable family existential locative refusal; Raatikainen limiting constants coding accidental; Pudlak 1601.01487 feasible incompleteness conjectures beyond NP coNP connect complexity proof difficulty hypothesis; natural proofs Razborov Rudich conditional pseudorandomness targets techniques constructivity largeness; Chow almost natural proofs barrier sensitive conditions; Aaronson independence P NP free floating speculation weak system weakness not conceptual difficulty)',
        'structural metaframe limits universal non locative frame cannot certify own limit budget limits contingent indexical neither names atom reversers structural limit specific separation incompleteness intractability frame certifies own limit',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; natural proofs conditional filters',
        'a metaframe-limits result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Resource search completeness originals (ECCC TR23-199 anticheckers conditional; Monniaux 2211.09572 complete proof system incomplete search procedure possible widening nonmonotonicity minor changes flip invariant found timeout outcome; LICS 1804.10507 complete abstract domain alpha mu b mu b bar a negative deduction licensed only completeness certificate; BMC ENTCS 2006 completeness threshold k exceeds CT structural verdict versus SAT time memory bounds resource report opposite meanings same output; Biere BMC CT absence up to cycle CT proves M models p sound complete bounded only; CAV 2011 linear thresholds smallest CT as hard model checking restricted cliquey class; MPL BMC predicate abstractions explicit CT bound; CBMC TACAS 2014 best effort TRUE FALSE within time bounds may be unsound)',
        'budget negative resource report cutoff budget completeness certificate CT structural verdict invariance under increase incomplete procedure not system reversers import atom budget shortfall timeout structural absence not found not derivable',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional antichecker filters',
        'a resource-search-completeness result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Wrong atom price originals (ECCC TR23-199 conditional SAT anticheckers; hardness magnification locality 1911.08297 Lemma 27 assume NP subset NC1 circuit over truth tables outputs anticheckers NP coNP selection existence counting MCSP not SAT; Ockham SEP caution not endorse more entities except conditions; Ockham IEP simplicity limits hypotheses every hypothesis risk more hypotheses more risk; overfitting Burnham Anderson extra parameters poor precision false variables included; SEP scientific method ad hoc auxiliary hypotheses save theory; conservative extension no new old language theorems import vocabulary only; Fig 6 import debited independence world gains no atom frame gains access)',
        'import against budget adds unneeded atom wall moves only frame closure differs import debit independence four questions did closure expand bound move provenance parsimony reversers import more search wrong atom necessary world gained primitive',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; conditional antichecker and NP subset NC1 filters',
        'a wrong-atom-price result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'reproducible-builds/model-checking/material-provenance/counterfactuals: the lineage is the proof, build record constitutive not documentation, reachability decided before search with typed verdicts, identity is formation lineage, counterfactual reported as shape not decision; conditional A only under NC1/feasible anticheckers'
new = 'reproducible-builds/model-checking/material-provenance/counterfactuals: the lineage is the proof, build record constitutive not documentation, reachability decided before search with typed verdicts, identity is formation lineage, counterfactual reported as shape not decision; + idempotent-closure/metaframe-limits/resource-search/wrong-atom-price: underivable vs unreachable-at-budget are opposite negatives with opposite remedies, closure search adds no atom by definition, metaframe limits non locative, completeness certificate separates verdict from timeout; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 169: underivable in principle vs unreachable at budget (30 Nov 2026)
 - Idempotent closure: search inside a closed reach is stationary by definition; failure carries no world information.
 - Metaframe limits: Godel/Tarski/Chaitin are structural and non-locative; neither names an atom nor licenses a separation.
 - Resource search: budget negative is a resource report unless a completeness certificate makes it structural.
 - Wrong atom: importing against a budget adds an unneeded atom; the wall moves only on contact with differing closure.
Derived: the two negatives issue opposite remedies; a wrong import is debited against independence. Reversers named;
none fired. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 169 CLOSED with four WATSON-derived negative-result rooms (idempotent closure / metaframe limits / resource search / wrong-atom price):
  - IDEMPOTENT CLOSURE: Fig 8 :32-34 "Closure is idempotent. Composing inside a closed set never leaves it, so no
    search, however long, adds an atom." cl(cl(X))=cl(X) is definitional; the closed sets are fixed points and cl(X)
    is the least closed superset. A search step composes inside cl(X), so it stays there; failure to find a new
    generator is guaranteed whether or not one exists outside. Idempotence licences only internal statements about
    a fixed closure system. Reversers failure-read-as-structure, secretly changing generating set, closed-local-reach
    promoted to global no-atom.
  - METAFRAME LIMITS: Fig 8 :34-39. Godel II, Tarski undefinability and Chaitin's constant are universal self-certification
    limits over a class of frames, never locative claims about a particular atom. SEP: Godel II says nothing about
    conclusive external proof; Chaitin's M is coding-accidental (Raatikainen) and does not make every high-H sentence
    unprovable (Calude); Tarski needs a stronger metalanguage. Pudlak's feasible-incompleteness is conjectural;
    natural proofs is conditional on pseudorandomness and targets techniques. Reversers structural limit used for a
    specific separation, incompleteness as intractability, frame certifying its own limit.
  - RESOURCE SEARCH: Fig 8 :41-43 "Underivable: go outside. Unreachable-at-budget: remedy is more search, not another
    atom." BMC shows the identical output "no counterexample" at the completeness threshold (structural verdict) or
    at timeout (resource report). Monniaux separates a complete proof system from an incomplete search procedure;
    Bonchi/Giacobazzi license a negative deduction only under domain completeness. CBMC best-effort answers may be
    unsound. Reversers import to fix budget, timeout as structural absence, not-found as not-derivable.
  - WRONG ATOM: Fig 8 :42-43 "Importing against a budget limit adds an atom that was not needed, and Figure 6 prices a
    wrong atom above starting from primitives." Fig 6 :23-25: wall moves only on contact with a frame whose closure
    differs; an import adds no atom to the world, the frame gains access and is debited against independence. Four
    diagnostic questions: did closure(Γ) expand? does the bound move only on differing closure? adopted import or
    convergent derivation? parsimony — does removing it restore the same reach? Ockham, overfitting and ad hoc
    auxiliaries corroborate. Reversers import-as-more-search, wrong atom as necessary primitive, frame-access as
    world-inventory.
Derived: underivable and unreachable-at-budget are opposite negatives with opposite remedies; a completeness
  certificate separates verdict from timeout; a wrong import is debited against independence. No source constructs
  an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or crosses Boolean P vs NP.
  Reversers named; none fired as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt.
  No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
