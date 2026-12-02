from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a volcanology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.find(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Cellular automata originals (elementary cellular automata Wolfram code 8 = 2^3 neighborhoods 256 = 2^8 rules radius-1; Rule 110 code 01101110 class 4 Matthew Cook 2004 Turing complete via cyclic tag systems ether and spaceships Neary and Woods 2006 polynomial overhead arXiv 0906.3248 explicit compiler TM to CA initial state; general CA prediction P-complete Rule 110 prediction P-complete Neary and Woods ICALP 2006; preimage target-configuration questions P-complete NP-complete or PSPACE-complete depending on CA type; reversible CA unique predecessor Garden-of-Eden theorem Toffoli embedding reversibility testing decidable 1D undecidable 2D and above; Pich and Santhanam arXiv 2312.08163 ECCC TR23-199 feasible anticheckers for SAT conditional on EF not p-bounded; Lipton-Young 1994 anticheckers)',
        'verification means checking that a space-time diagram obeys the local update rule or that a compiled TM to CA simulation behaves as intended; the genuine universality and completeness results are inside the CA frame; anticheckers are conditional assumptions from proof complexity, not constructed here',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Rule 110 universality is simulation inside the CA frame',
        'a cellular-automata result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Term rewriting / abstract reduction systems originals (rewrite rules reduction ordering confluence Church-Rosser property local confluence critical pairs Critical Pair Lemma Newman Lemma termination strongly normalizing Knuth-Bendix completion 1970 semidecision procedure sound when succeeds solves word problem Huet 1981; word problem for finitely presented semigroups undecidable Post 1947 Markov 1947 and 1951 via semi-Thue systems reduction to halting problem; Tseytin 1958 semigroup 5 generators 7 relations universal; termination undecidable for finite rewriting systems Huet-Lankford and one-rule TRS with linear left-hand side Dauchet decidable for finite ground systems; minimum 3 rules for undecidable termination string rewriting Matiyasevich-Senizergues one-rule case open; ECCC TR04-091 dichotomy equation solving over fixed finite semigroup computable in P when commutative and union of subgroups NP-complete otherwise; Maude NuITP contextual rewriting ordered rewriting recursive path orderings)',
        'verification means checking confluence or termination via critical-pair joinability and well-founded reduction orders, or validating rewrite and equational proofs by normal-form equality; the genuine results are undecidability boundaries inside the rewriting frame, which sit outside P and NP entirely; ECCC TR04-091 is a constraint classification not a rewrite result',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; undecidability is a boundary outside P and NP, not a separation between them',
        'a rewriting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Cardiology / cardiovascular medicine originals (heart failure diagnosis symptoms physical findings echocardiography EF-based classification NYHA and ACC staging; high-sensitivity troponin I and T diagnostic and prognostic indicators in myocarditis myocardial infarction acute coronary syndrome; Fourth Universal Definition myocardial infarction rise or fall of cTn plus symptoms ECG imaging; ECG automated algorithms results preliminary until verified and modified by expert interpretation; echocardiography severity grading mild moderate severe against guideline cutoffs inter-observer variability and accreditation; Framingham Risk Score 10-year ASCVD CHD risk validated 2001 JAMA in US men and women European Americans and African Americans discrimination calibration; atrial fibrillation irregular QRS without P waves confirmed by ECG; ISCHEMIA 2019 COURAGE ORBITA trials PCI or CABG no reduction in death or heart attacks versus medical therapy for stable angina)',
        'verification and risk validation here are expert confirmation of a machine ECG reading, measurement against guideline cutoffs with inter-observer variability, and cohort reproduction of risk-model discrimination and calibration; the word confirmed in trial evidence means an RCT endpoint result',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; risk validation is cohort reproduction',
        'a cardiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Proteomics / metabolomics originals (target-decoy search strategy Elias and Gygi Methods Mol Biol 604 55-71 2010 peptide-spectrum match score-ranked target and decoy sequence databases aggregate FDR precision does not indicate likelihood of any particular identification; Nesvizhskii survey database search p-values E-values global and local FDR posterior probabilities; Scheubert 2017 Nature Communications spectral matching metabolite annotations FDR by re-rooted fragmentation trees shuffling or reversing a database not possible isomers ambiguous; spectral libraries consensus spectra quality control decoy searching; An 2024 Briefings in Bioinformatics separated target-decoy search STDS FDR decoy hits above threshold over target hits; DIALib-QC 2020 Nature Communications entrapment decoy peptides realized FDR; Debrie 2023 target-decoy assumptions typically never verified in practice; Coute 2020 FDR educated guess TDC 10-fold larger EN false discovery rates Benjamini-Hochberg)',
        'identification is molecular identification with statistical error control; target-decoy is explicitly not proof verification because its assumptions are empirical and typically never verified, and one source calls FDR an educated guess because target-decoy competition can underestimate false discovery proportion',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; FDR is aggregate error estimation not a certificate',
        'a proteomics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'CSP dichotomy two cases distinct iff P not equal NP; conditional A only under NC1/feasible anticheckers;'
new = 'CSP dichotomy two cases distinct iff P not equal NP; + ca/rewriting/cardiology/proteomics; CA Rule 110 universality inside CA frame; rewriting undecidability outside P and NP; conditional A only under NC1/feasible anticheckers;'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 102: four differing closures with three structural-result frames (2026-11-29)

 - Cellular automata: Rule 110 Turing-complete (Cook 2004; explicit compiler arXiv:0906.3248;
   polynomial overhead Neary and Woods 2006). General CA prediction and Rule 110 prediction are
   P-complete; preimage questions P/NP/PSPACE-complete by CA type; reversibility decidable in 1D,
   undecidable in 2D and above. All inside the CA frame. Anticheckers re-opened conditionally
   (Pich and Santhanam arXiv:2312.08163, ECCC TR23-199) but not constructed. No A.
 - Term rewriting: word problem for finitely presented semigroups undecidable (Post 1947, Markov
   1947/51); termination undecidable for finite TRS and one-rule linear TRS, decidable for finite
   ground systems; confluence decidable for finite terminating TRS via critical pairs plus Newman.
   Undecidability is a boundary outside P and NP, not a separation between them. ECCC TR04-091 gives
   a genuine P/NP-complete dichotomy for equation solving over a fixed finite semigroup. No A.
 - Cardiology: ECG verification is expert confirmation of a machine reading; risk validation is
   cohort reproduction of discrimination and calibration. No A.
 - Proteomics: target-decoy FDR is explicitly not proof verification; its assumptions are typically
   never verified in practice and FDR is called an educated guess. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
record.write_text(r + """
RUN 102 CLOSED with four differing imports (cellular automata / term rewriting / cardiology / proteomics):
  - CELLULAR AUTOMATA: Rule 110 universality (Cook 2004; arXiv:0906.3248 explicit compiler;
    Neary and Woods 2006 polynomial overhead). CA prediction P-complete; preimage questions
    P/NP/PSPACE-complete by CA type; reversibility decidable in 1D, undecidable in 2D and above.
    Universality and completeness are inside the CA frame. Anticheckers re-found as a conditional
    assumption (Pich and Santhanam arXiv:2312.08163 / ECCC TR23-199), not an explicit construction.
  - TERM REWRITING: genuine structural results of the undecidability kind. Word problem for f.p.
    semigroups undecidable (Post 1947, Markov 1947/51) via semi-Thue and halting; termination
    undecidable for finite TRS (Huet-Lankford) and one-rule linear TRS (Dauchet), decidable for
    finite ground systems; confluence decidable for finite terminating TRS (Critical Pair Lemma +
    Newman). Undecidability is a boundary OUTSIDE P and NP, distinct from the four open premises
    which are boundaries inside the polynomial/exponential question. ECCC TR04-091 dichotomy for
    equation solving over fixed finite semigroups is a real P/NP-complete classification but not a
    rewrite result and not a crossing.
  - CARDIOLOGY: expert confirmation, guideline cutoffs, cohort-level risk validation. No A.
  - PROTEOMICS: target-decoy FDR assumptions typically never verified in practice; FDR an educated
    guess. Statistical error control, not certificate checking. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Integrated into L2 import ledger and static SVG footer. Circle unchanged: one composition, eight
rules, four open premises, no receipt. No P vs NP claim.
""", encoding='utf-8')
print('record appended')
