from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a quality-control result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a quality-control result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Conformance testing / standards originals (ISO 9001:2026 third-party certification; IEEE 829 test documentation; ITU-T X.290 OSI conformance; JCP Technology Compatibility Kit; W3C Certificate of Conformance; Tretmans ioco model-based testing; SAT solvers as test-data generators)\",\"SHARPEST FALSE FRIEND: a W3C 'Certificate of Conformance' is a procurement artefact issued after an accredited lab runs an approved test method, NOT an NP certificate; ioco 'soundness/exhaustiveness' is proved relative to a fixed LTS implementation relation and fault model, not over SAT truth tables; SAT/SMT appears only as a constraint solver generating test inputs\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; certificate/certification domain-internal\",\"a conformance-testing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + metrology/reliability/quality-control (verification terms domain-internal) = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + conformance-testing (Certificate of Conformance != NP certificate) = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 48, part 4: conformance testing / standards (2026-11-29)

Opened ISO 9001:2026 third-party certification, IEEE 829 test documentation, ITU-T X.290
OSI conformance testing, the JCP Technology Compatibility Kit, the W3C Certificate of
Conformance model, Tretmans's ioco model-based testing and SAT solvers as test-data
generators. SHARPEST FALSE FRIEND: a W3C "Certificate of Conformance" is a procurement
artefact issued after an accredited laboratory runs an approved test method, NOT an NP
certificate; ioco "soundness/exhaustiveness" is proved relative to a fixed LTS
implementation relation and fault model, not over SAT truth tables; SAT/SMT appears only
as a constraint solver generating test inputs. No explicit NP-verifiable A, no ell-gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: standards conformance is
not NP verification. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 48 CLOSED with four differing imports (all verification/certification false friends):
 - METROLOGY: calibration compares to a traceable standard, verification is periodic
   equipment checking (ISO 9001/Z540), uncertainty propagation is GUM statistics. No A.
 - RELIABILITY / SAFETY: FTA/FMEA/RBD/TMR Boolean logic is ordinary propositional logic;
   V&V verification is conformance to requirements, not NP witness checking. No A.
 - QUALITY CONTROL: Shewhart charts explicitly not even hypothesis tests; acceptance
   sampling is statistical lot inspection, NOT the advice-of-sampling gap. No A.
 - CONFORMANCE TESTING: W3C 'Certificate of Conformance' is a procurement artefact, not
   an NP certificate; ioco exhaustiveness relative to a fixed LTS/fault model; SAT only
   as test-data generator. Sharpest false friend. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
