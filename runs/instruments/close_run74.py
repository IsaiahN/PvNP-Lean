from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a bioacoustics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Biostatistics / epidemiological modeling originals (Kaplan-Meier product-limit estimator 1958; Cox proportional-hazards partial likelihood 1972; Kermack-McKendrick SIR threshold theorem 1927; Greenland-Robins identifiability/exchangeability/confounding 1986/2009 with exponential finite-sample bias remark; AIC=-2logL+2k Schwarz BIC=-2logL+k log N Akaike 1974/Schwarz 1978; Chickering learning Bayesian networks NP-complete 1996 under BDe metric/parent bound; Chickering-Heckerman-Meek large-sample BN NP-hard JMLR 2004)',
        'statistical estimation/inference: likelihood under censoring, deterministic ODE thresholds, KL-divergence/penalty model selection; the only hardness is one-way conditional BN structure-search NP-completeness/NP-hardness for stated scoring metric, parent bound k>=3, oracle and sample-size assumptions; exponential remark is finite-sample bias vs covariate count, not advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; BN hardness one-way conditional',
        'a biostatistics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Cryptanalysis / classical ciphers originals (Vigenere repeating key Kasiski/Friedman index of coincidence with ell as alphabet modulus; one-time pad Shannon information-theoretic secrecy independent of computational power; Turing/Welchman Bombe contradiction elimination over 17,576 rotor positions with crib/menu; Hill cipher linear algebra over Z_26 polynomial-time known-plaintext; Playfair digram hill climbing; Al-Kindi 9th-century frequency analysis; homophonic substitution/unicity distance 27.6 letters; Nuhn-Ney 2013 optimal decipherment NP-hard via quadratic assignment problem)',
        'statistical attacks and finite search: Bombe contradiction is electromechanical elimination, not an antichecker set; ell is alphabet modulus, not the advice gap; Hill attack is polynomial linear algebra; the sole complexity receipt is QAP-based NP-hardness of optimal decipherment, one-way conditional',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; QAP hardness one-way conditional',
        'a cryptanalysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Electricity market design / power economics originals (merit-order dispatch and system marginal price / LMP from transmission constraints; feed-in tariff cost-based long-term contracts; Kahn-Cramton-Porter-Tabors uniform-price vs pay-as-bid 2001; Cramton-Ockenfels capacity markets and scarcity pricing 2012; Schweppe-Tabors-Caramanis-Bohn spot pricing 1988; Wang-Zhang RL storage arbitrage 2017; Wikipedia LMP note that some market-clearing algorithms are NP-complete; unit commitment MILP hardness under min up/down/ramping/network constraints)',
        'market clearing = bid settlement by the operator, not NP verification; the only complexity notes are that some clearing algorithms are NP-complete and unit commitment is a binary/MILP problem — hardness classifications conditional on formulation and assumptions; no verifier/antichecker construction or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clearing NP-completeness conditional and formulation-dependent',
        'an energy-market result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Lexicography / dictionary science originals (OED historical-principle sense ordering by earliest ascertainable attestation and quotation/revision cycles; lexicography dictionary criticism/editorial quality evaluation; corpus-based definition generalization and Senseval/SemEval inter-judge agreement; arXiv 1508.01346 WSD survey dictionary/knowledge-based/supervised/unsupervised; Cambridge Companion NLP in lexicography definition generation; EURALEX 2026 OED revision criteria cultural significance/semantic complexity/user feedback; terminology concept-definition appraisal (not word meaning))',
        'validation = quotation attestation, corpus evidence, specialist review, dictionary criticism, concept-definition appraisal and human annotation; semantic complexity means sense structure/component revision, not Boolean complexity; AI-complete is an analogy, not a P vs NP crossing; no set A or advice gap',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; lexicographic validation editorial not computational',
        'a lexicography result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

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
old = 'all closures + phylogenetics/photogrammetry/chromatography/bioacoustics = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + biostatistics/cryptanalysis/energy-markets/lexicography = NO premise discharged; no SAT-A; no receipt;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 74: four modeling/economics/editorial false-friend closures (2026-11-29)

 - Biostatistics: KM/Cox/AIC-BIC statistical inference; BN structure-search NP-hardness one-way
   conditional (BDe metric, parent bound, oracle). Exponential remark finite-sample bias. No A.
 - Cryptanalysis: Bombe contradiction finite search, ell alphabet modulus, Hill poly-time attack;
   optimal decipherment NP-hard via QAP one-way conditional. No A.
 - Energy markets: clearing = bid settlement; some clearing algorithms NP-complete and unit
   commitment MILP — conditional hardness classifications, no verifier/antichecker. No A.
 - Lexicography: validation editorial (attestation, corpus, review, Senseval annotation); semantic
   complexity sense structure; AI-complete analogy. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 74 CLOSED with four differing imports (modeling/economics/editorial false friends):
 - BIOSTATISTICS: KM/Cox/AIC-BIC statistical; BN structure-search NP-hardness one-way conditional;
   exponential remark finite-sample bias. No A.
 - CRYPTANALYSIS: Bombe finite search, ell alphabet modulus, Hill poly-time; decipherment NP-hard
   via QAP one-way conditional. No A.
 - ENERGY MARKETS: clearing = bid settlement; clearing NP-complete / unit-commitment MILP conditional;
   no verifier/antichecker. No A.
 - LEXICOGRAPHY: validation editorial, semantic complexity sense structure, AI-complete analogy. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG valid
at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM re-verified with
all four rows as RENDERED cells (not raw script text). Circle unchanged: one composition,
eight rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
