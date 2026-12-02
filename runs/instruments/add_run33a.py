from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an archaeology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an archaeology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Philosophy of science originals (Popper falsification/critical rationalism; Lakatos negative/positive heuristics protective belt; Kuhn paradigms/anomalies/revolutions; Hempel HD disconfirmation; truthlikeness Tichy-Miller defect)\",\"SHAPE CHECK: 'reverser'-like language is METHODOLOGICAL only — Popper's potential falsifiers (one counter-instance refutes a universal law, basic statements by convention), Lakatos's modus tollens redirected into an auxiliary protective belt, Kuhnian paradigm replacement, HD disconfirmation as plain logical inconsistency, truthlikeness as truth-content vs falsity-content over sentences\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; falsification is not a verifier/antichecker pair\",\"a philosophy-of-science result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + PCC/archaeology = NO premise discharged; Solver-Paradox RETRACTED (relativizes); Anti-Checker Hypothesis REFUTED; VP!=VNP not Boolean; no receipt;'
new = 'all closures + philosophy-of-science (falsification methodological, not antichecker) = NO premise discharged; Solver-Paradox RETRACTED; Anti-Checker Hypothesis REFUTED; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 33, part 2: philosophy of science (2026-11-29)

Opened Popper's falsification and critical rationalism, Lakatos's negative/positive
heuristics and protective belt, Kuhn's paradigms/anomalies/revolutions, Hempelian HD
disconfirmation and truthlikeness (Tichy-Miller defect). SHAPE CHECK: 'reverser'-like
language is methodological only — potential falsifiers, modus tollens redirection
into an auxiliary belt, paradigm replacement, disconfirmation as logical
inconsistency, truth-content vs falsity-content over sentences. No explicit NP-
verifiable antichecker set over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a philosophy-of-science
result yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
