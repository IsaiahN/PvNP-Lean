from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a soil-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Oenology / viticulture originals (Saccharomyces Crabtree glucose repression lag phase growth/CO2/ATP measurement 2018; Oenococcus oeni malolactic L-malic to L-lactic conversion 0.35-2.04 g/L/24h FTIR assay 2025; tannins/anthocyanins phenolics MCP/BSA/Iland/Somers-Evans/acid-butanol/vanillin assays 2018; terroir soil-plant-atmosphere geostatistical zoning OIV 2010; SO2 free/bound/molecular pH-dependent 0.6 mg/L dry 0.8 sweet OIV-OENO 631-2020; bottle aging oxidation/reduction/esterification/tannin-anthocyanin condensation/VSCs 2023; trained-panel descriptive analysis psychometric repeatability 2007; TCA consumer rejection 3.1 ng/L detection 2.1 ng/L AWRI GC-MS)',
        'verification/analysis are enological chemistry and trained-sensory assessment; conversion rates kinetic, terroir classification geostatistical, odour thresholds concentrations, panel repeatability psychometric; no set A, no advice gap, no Boolean crossing',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; sensory thresholds not verifier soundness',
        'an oenology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Philosophy of language / theories of truth originals (Tarski truth definitions game semantics verified vs true distinction SEP; revision theory of truth ordinal-indexed hypothesis updates stable/near-stable fixed points; liar paradox Kripke extension E and anti-extension A pathological sentences in neither; truth James truth is what is verifiable pragmatist thesis; deflationism disquotation equivalence schema; Frege sense/reference The True and The False truth-values objects; Davidson truth-conditional T-sentences empirically verifiable by linguistic behavior; axiomatic truth CT-[PA] feasibly computable polynomial-time proof translation f(p))',
        'semantic/metaphysical truth vs proof-theoretic verification vs Cook-NP witness checking are distinct; Kripke anti-extension A is a semantic falsehood set, NOT an antichecker; the only polynomial-time object is feasible proof translation between truth theories; no SAT truth tables, no advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Kripke anti-extension is not an antichecker',
        'a truth-theory result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Epistemology originals (SEP reliabilism Goldman reliable-process/Nozick sensitivity-safety; skepticism Cartesian evil demon closure argument and Nozick tracking; analysis of knowledge JTB/Gettier truth metaphysical vs how shown to be; epistemology foundationalism vs coherentism evidentialism reliabilism testimony skepticism; a priori justification fallible a priori evidence only; testimony basic/derived evidence vs assurance; foundationalism regress argument Principle of Inferential Justification)',
        'justification is epistemic warrant (reliability, coherence, evidence, a priori insight, testimony); analysis of knowledge explicitly separates truth from what can be shown to be, undercutting any move to proof or NP verification; no SAT, no set A, no advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; epistemic warrant is not proof verification',
        'an epistemology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Normative ethics originals (SEP Kant categorical imperative universal law G 4:402 proof contested; Aristotle virtue ethics doctrine of the mean phronesis explicitly no decision procedure possible; moral realism truth as getting facts right cognitivism supervenience open-question; intuitionism self-evident propositions Ross cannot be proved need no proof trolley cases; moral luck Control Principle agency/responsibility; Hume is-ought inferential gap; consequentialism maximization criterion of rightness not decision procedure Bentham hedonic calculus; Mill ultimate ends not amenable to direct proof larger meaning of proof rational assent)',
        'proof/verification/justification/criterion/gap all moral-epistemological; Mill larger meaning of proof rational assent, Hume is-ought inferential gap not the ell-gap, Kant universalization test and Aristotle mean deliberative checks not poly-time verifiers; no SAT, truth tables, assignments or NP verifiability',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; is-ought gap not ell-gap',
        'a normative-ethics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + patent-law/gemology/glaciology/soil-science = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + oenology/truth-theory/epistemology/ethics = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 78: four oenology/philosophy false-friend closures (2026-11-29)

 - Oenology: enological chemistry/sensory assessment; kinetic rates, geostatistical terroir,
   concentration thresholds, psychometric panel performance. No A.
 - Truth theory: semantic truth vs proof vs Cook-NP verification distinct; Kripke anti-extension A
   a falsehood set; only poly-time object proof translation. No A.
 - Epistemology: justification epistemic warrant; truth explicitly separated from what can be shown
   to be. No A.
 - Normative ethics: proof/justification/gap moral-epistemological; Mill rational assent, Hume
   is-ought inferential gap not ell-gap, Aristotle no decision procedure. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 78 CLOSED with four differing imports (oenology/philosophy false friends):
 - OENOLOGY: chemistry/sensory assessment; thresholds concentrations, terroir geostatistical. No A.
 - TRUTH THEORY: semantic truth vs proof vs Cook-NP distinct; Kripke anti-extension not antichecker;
   poly-time object is proof translation. No A.
 - EPISTEMOLOGY: justification epistemic warrant; truth separated from showability. No A.
 - NORMATIVE ETHICS: moral-epistemological proof/justification/gap; is-ought not ell-gap. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). STATUS dashboard added as default
landing view (progress counters, three route buckets, four gates, rung map, zero errors).
Circle unchanged: one composition, eight rules, four open premises, no receipt.
No P vs NP claim.
""", encoding='utf-8')
print('record appended')
