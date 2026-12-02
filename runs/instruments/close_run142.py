from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a wellbeing-measure result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Static analysis and reachability originals (Cousot Cousot 1977 abstract interpretation unified lattice fixpoints global properties extreme fixpoints Tarski optimizations not carried absence certainty feasibility; Monniaux completeness personal view sound no false negatives complete proof system incomplete search widening fail invariants names variables dramatic changes non relational loses x=y z in minus 1 1 instead 0 0; Inductive reachability witnesses 2007 underapprox states reach target overapprox certifies unreachable symbolic execution fails general loops; acyclicity analysis 1206.2188 may edge present maybe absent sound unreachable absent reachability concretization; CRN reachability ECCC TR15-140 continuous polynomial Sub CCRN REACH NP complete; up to techniques LICS 2018 sound default completeness separate false alarms price; Dyck reachability undecidable overapprox on demand masking)',
        'decidability before search abstract fixpoint over lattice returns shape invariant antichain witness not trace name unreachable verdict only sound overapprox target intersection gamma R empty reachable maybe unknown silence three valued reversers sound coarse bottom collapsed everything unreachable representation gap cannot name x y incomplete search timeout widening read absence Cousot norm no action without certainty',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; CRN NP completeness within CRN',
        'a static-reachability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Counterfactual and contrastive explanation originals (SEP counterfactuals 2025 Caesar brutality versus weaponry context sensitive nearest world selected context; metaphysics causation ternary quaternary c c star e e star contrasts van Fraassen Hitchcock Schaffer foil part question; counterfactual theories but for c e if c not occur e not occur failures preemption late preemption trumping overdetermination dependence sufficient not necessary; causal models Halpern Suzy Billy window shattering actual cause but no counterfactual dependence minimal witness X held fixed Z; Pearl do calculus revis 2012 identifiability Q M1 Q M2 assumption set A not antichecker homonym; Dyrkolbotn 2017 overdetermining cause in Cause but not ButFor; Shpitser Pearl 2008 w graph P y_x y prime x prime not identifiable from all experiments P star; Lipton 1991 why P rather than Q contrastive causal triangulation Mill difference)',
        'provenance pedigree only contrastive adds foil Q difference condition minimal witness set X held fixed Z identifiability status what could have concluded what would have had true differ reversers nearest world selected answer known Goodman Quine overdetermination every but for fails counterfactual not identifiable from data authored model not ground',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Pearl assumption set A homonym',
        'a counterfactual-explanation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Retrosynthesis and synthetic accessibility originals (Ertl 2009 SAscore fragment PubChem frequencies complexity penalty 1 10 rank no path val r squared 0.890 chemists ease synthesis not constant evolves new methods reagents building blocks cannot reconstruct full path; Segler 2018 planning syntheses deep neural symbolic AI building block set specified before search solved all molecules building blocks reward 1 else minus 1 max depth unsolved rules cover 79 52 percent post 2014 all pre 2015 82 percent missing 18 novel types value precursor availability; verification guided 2610.38245 topological solvability 90.5 percent verified 30.5 percent route only certificate product verdicts equals 1 feedback 51.1 to 62.6 early negative root delayed 61.1 to 71.1; reaction precedents 2610.40249 parameters frozen corpus expansion 13.0 to 58.0 and 4.9 to 23.1 helps only transformation present selected; bench 2026 53 routes four points correct target supported transformation practical experimental; ECCC TR17-144 succinct lower bounds anticheckers conditional; Pich Santhanam A_n SAT poly size witnesses ell gap conditional; CCC 2026 EF antichecker correctness assumption)',
        'retrosynthetic search returns shape positions partial rewards policy front not route solvability relative pre fixed inventory R graph closes certificate product zero what import building blocks precedents verdicts new reagents missing primitive not nameable reversers unavailable building block templates author answer predicted route reported executed; agent true flag for Pich Santhanam A downgraded filter conditional no receipt',
        'DOWNGRADED agent true flag A_n SAT conditional on feasible anticheckers EF not p bounded; no unconditional explicit NP-verifiable A; no ell-gap realized; no Boolean crossing',
        'a retrosynthesis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Discoverability and hindsight originals (Fischhoff 1975 hindsight not foresight outcome knowledge unjustified increase perceived predictability judge unaware; SEP epistemic game ex ante little known structure players beliefs ex post game over decisions open different information states domain error; Henriksen Kaplan 2003 investigations anchored outcome risk not capture complexities uncertainties sharp end why actions made sense time; Oeberst Goeckenjan 2016 84 professional judges biased negligence hindsight countermeasure expert only information available defendant time; Spradley 1983 state art aggregate technical scientific knowledge existing time industry related fields impossible safer given knowledge technology manufacture; Roe v Minister Health must not look 1947 accident 1954 spectacles EC directive state scientific technical knowledge relevant time reasonable discoverability; Irish LRC 1998 harder measure conduct later standards prevailing time conduct; hindsight radiologist knows abnormality overestimates naive detectability unblinded expert review corrupted)',
        'reviewer fixes library incident date Gamma_t derivable then not Gamma_now reach derived can fall output shape out reach with library as stood counterfactual what import needed missing primitive not nameable now holds it separate underivable all then from in closure not found budget; reversers outcome knowledge unauthorised import checker produce what checks peer review later library',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Clay oracle set A relativisation artefact',
        'a discoverability result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'the anchor is legitimate only when the question is constitutively about it, otherwise an instrument wrong on axes it does not measure; conditional A only under NC1/feasible anticheckers'
new = 'the anchor is legitimate only when the question is constitutively about it, otherwise an instrument wrong on axes it does not measure; + static-reachability/counterfactual/retrosynthesis/discoverability: could this have been reached with the library as it stood is decidable before search, returns a shape not a name, unreachable is a verdict but silence is not; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 142: decidability before search (WATSON derived) (2026-11-29)
Fig 6 :128-141 mined: could this have been reached at all, with the library as it stood, is answerable
before searching and returns a shape, not a name. Four differing rooms all close negative; one flag downgraded.
 - Static reachability: abstract fixpoint gives MAYBE/UNREACHABLE/UNKNOWN; only a sound over-approximation
   proof licenses the negative; a missing witness is silence.
 - Counterfactuals: a contrastive foil, minimal witness set and identifiability turn "what would have had
   to be true" into a check; otherwise it is an authored nearest world.
 - Retrosynthesis: 90.5% topological vs 30.5% verified solvability; a solve proves wiring, never capability.
 - Discoverability: ex ante and ex post are different information states; outcome knowledge is an
   unauthorised import that makes the unreachable look obvious.
Derived: unreachable is a verdict with a certificate, not a silence; narrow in effect terms, never name the
missing primitive. Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 142 CLOSED with four WATSON-derived decidability rooms (static reachability / counterfactuals / retrosynthesis / discoverability):
  - STATIC REACHABILITY: an abstract fixpoint answers global reachability before search and returns a shape.
    Three-valued: MAYBE (sound over-approximation), UNREACHABLE (verdict with proof target intersect gamma(R#)
    empty), UNKNOWN (silence). Cousot-Cousot: optimizations "are not carried in the absence of certainty."
    Reversers sound-but-coarse bottom collapse, representation gap (cannot name x=y), widening/timeout silence.
  - COUNTERFACTUALS: provenance gives pedigree, not contrastive rightness. A check needs a foil Q fixed by the
    question (Lipton), a minimal witness set X with held-fixed Z (Halpern), and identifiability (Shpitser-Pearl's
    w-graph is not identifiable even from all experiments). Reversers nearest world selected after the verdict
    (Goodman/Quine), overdetermination where every but-for cause fails (Suzy/Billy), unidentifiable counterfactuals.
  - RETROSYNTHESIS: a search returns a shape (positions, partial rewards, policy front), not a route; solvability
    is terminality relative to a pre-fixed inventory R. Verification-guided: 90.5% topological vs 30.5% verified
    solvability. Imports building blocks, precedents, feasibility verdicts. "A synthetic solve proves wiring and
    never capability." Reversers unavailable building block, templates authoring the answer, prediction reported
    as execution. FLAG DOWNGRADE: Pich-Santhanam's A_n^{SAT_n,s} is conditional on feasible anticheckers and
    EF not p-bounded; downgraded to FILTER under Fig 9 :60.
  - DISCOVERABILITY: ex ante and ex post are different information states. Review must fix the library at the
    incident date (state of the art at manufacture; "must not look at the 1947 accident with 1954 spectacles").
    Outcome knowledge is an unauthorised import; Fischhoff and the 84-judge study show foreseeability inflates.
    Underivable at all then versus in the closure but not found at that budget are different facts.
Derived: unreachable is a verdict with a certificate, silence is not; narrow in effect terms and never name
the missing primitive. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
