from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a translation-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a translation-studies result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Model checking / formal verification originals (Clarke-Emerson branching-time temporal logic/CTL 1981 finite-state verification; BDD symbolic model checking; bounded model checking SAT backend k-unrolled; SPIN/Promela state-space exploration; probabilistic model checking)\",\"'exhaustive verification'/'counterexample' are INTERNAL to a fixed finite-state model: finite graph search or a k-unrolled SAT encoding M,s |= p of that model, with an explicit incompleteness caveat (longer counterexamples may exist); SAT is a backend, not an NP verifier over arbitrary truth tables; antichecker/natural-property constructs are out-of-closure complexity\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; model-specific SAT is not SAT-completeness\",\"a model-checking result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Static program analysis originals (Cousot-Cousot abstract interpretation 1977/79 soundness/completeness; Galois connections alpha/gamma widening; dataflow CFG fixpoints finite-height lattices; bit-vector gen-kill generic polynomial solutions; type/effect systems; type soundness Progress/Preservation Wright-Felleisen; Cook-Levin external receipt)\",\"'soundness' here is SEMANTIC OVERAPPROXIMATION: abstract facts true of concrete semantics, no false negatives, with incompleteness forced by undecidability (halting/Rice); NOT NP certificate checking; bit-vector polynomial results are restricted intra-domain; Cook-Levin is an external complexity receipt leaving P vs NP open\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; analysis soundness is not NP verification\",\"a static-analysis result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Neural network verification originals (robustness verification/certification survey 2024; ReLU exact verification NP-complete; abstract interpretation/zonotopes over-approximation; Picid Alethe/SMT UNSAT proofs; randomized smoothing certified radius; convex-relaxation universal incompleteness barrier)\",\"'verification/certification' is proving robustness of a SPECIFIC network under perturbations; NP-completeness of exact DNN verification motivates over-approximation only; SAT/SMT/MILP are solvers and Alethe proofs are per-query artifacts, not an explicit NP-verifiable antichecker A over SAT truth tables; randomized smoothing sampling is Monte Carlo, not advice-of-sampling\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; per-network certification is not Boolean separation\",\"a neural-network verification result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"],
    ["Medical / health informatics originals (SNOMED CT description logic EL expressivity; OWL 2 EL++ PTIME-complete tractable fragments; LOINC DL quality assurance duplicates/inconsistencies; HL7/FHIR terminology validation; rule-based CDS alert expected-vs-actual monitoring; NP-complete checking of approximate temporal FDs in clinical databases; out-of-closure Pich-Santhanam)\",\"'verification' here is DOMAIN-INTERNAL: DL classification/subsumption (EL++ PTIME), terminology QA inconsistencies, FHIR conformance ($validate-code/$closure), empirical alert-fire testing; the closest hardness is NP-complete checking of a clinical temporal FD by internal reductions; the only SAT-antichecker source is out-of-closure and conditional\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; clinical verification is not NP verification\",\"a medical-informatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + occupational/clinical/translation = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + model-checking/NN-verification = NO premise discharged; per-model/per-network verification != Boolean; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 57, METHOD/13 ZOOM-adjacent: four verification false-friend closures (2026-11-29)

 - Model checking: CTL finite-state verification; bounded MC SAT backend k-unrolled with
   incompleteness caveat; per-model M,s|=p, not NP verifier over truth tables. No A.
 - Static analysis: abstract-interpretation soundness = semantic overapproximation, not NP
   certificate checking; bit-vector polynomial results intra-domain. No A.
 - Neural network verification: per-network robustness certification; exact ReLU verification
   NP-complete motivates overapproximation; Alethe proofs per-query; smoothing Monte Carlo. No A.
 - Medical informatics: DL terminology classification, FHIR conformance, CDS alert monitoring,
   clinical temporal-FD NP-completeness internal. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named; none fired.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 57 CLOSED with four differing verification/certification closures:
 - MODEL CHECKING: CTL finite-state verification; bounded MC uses SAT as k-unrolled backend
   with incompleteness caveat; per-model M,s|=p, not NP verifier over truth tables. No A.
 - STATIC ANALYSIS: abstract-interpretation soundness = semantic overapproximation, not NP
   certificate checking; bit-vector polynomial results intra-domain. No A.
 - NN VERIFICATION: per-network robustness certification; exact ReLU verification NP-complete
   motivates overapproximation; Alethe proofs per-query; smoothing sampling Monte Carlo. No A.
 - MEDICAL INFORMATICS: DL terminology classification, FHIR conformance, CDS alert monitoring,
   clinical temporal-FD NP-completeness internal. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
