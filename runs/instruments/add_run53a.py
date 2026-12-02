from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a horticulture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
rows = '''a horticulture result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["ZOOM AUDIT - premise discharge sweep (ECCC TR26-052 Pessiland; TR26-316 semantic AC0[2]-Frege; arXiv 2604.28172 tree-like bounded-line Frege; Efficient Adversaries CCC 2026; Pich-Santhanam JACM 73(2) 2026; arXiv 2611.07972 NE win-win; TR26-118 E^prMA/1; NOVA synthesis)\",\"fresh 2026 sweep DISCHARGES NOTHING: ell-gap a characterization with the gap OPEN and a Lemma 5.10 flaw forcing weakening to ell/polylog; EF lower bounds only for WEAKER semantic/tree-like fragments; circuit lower bounds for LARGER classes (NE, E^prMA/1) or win-win disjunctions; Pich-Santhanam calls E-hardness an assumption and says 'we seem very far from establishing these conjectures'\",\"no premise discharged; no Boolean receipt; barriers firm\",\"a 2026 report discharging any of the four premises\"],
    ["ZOOM AUDIT - homological P!=NP preprint arXiv 2510.17829 (Tang v1/v2; Baez Mathstodon refutation; HN repo-404; OpenAlex W4416054735; local TDA/analogue records)\",\"v2 SILENTLY DROPPED the 'formally verified in Lean 4' claim and renamed the paper; no repo/code (advertised GitHub 404); named expert refutation (Baez) of load-bearing Theorems 3.14/3.24/4.1 and the undefined 'computational topology'; OpenAlex not accepted/published, 0 citations/reviews; local lineage independently found Thm 4.1 begs the question; NOT withdrawn but NOT validated\",\"no independently checked receipt; unvetted preprint demoted by expert refutation\",\"an independently validated homological P vs NP receipt\"],
    ["ZOOM AUDIT - Solver's Paradox arXiv 2511.14665 (v1 2025-11-18 structural obstruction vs NP; v2 2026-11-23 withdrawal + Rocq mechanization)\",\"author's own v2 version comment WITHDRAWS v1's P vs NP structural obstruction and concedes the construction RELATIVIZES; v2 survives as a Rocq-mechanized purely syntactic diagonal/certification hierarchy (tower growth, evaluator lower bounds) that explicitly separates evaluation of the language from its expressions, NOT SAT from a resource-bounded class; Rocq receipts certify diagonal statements, not P vs NP\",\"v1 claim withdrawn; no unrelativized Boolean receipt; no P vs NP crossing\",\"an unrelativized Boolean receipt from the diagonal/certification hierarchy\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, rows, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + forestry/horticulture(frontier sources) = NO premise discharged; no SAT-A; no receipt;'
new = 'ZOOM AUDITS: homological P!=NP preprint REFUTED (Baez); Solver-Paradox v1 WITHDRAWN; premise sweep discharges NOTHING; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 53, METHOD/13 ZOOM - pseudo-receipt audits (2026-11-29)

Saturation signal (agents returning frontier sources) triggered a zoom auditing the
recurring pseudo-receipts themselves.

Premise discharge sweep: NOTHING discharged. TR26-052's ell-gap is a characterization
(gap OPEN, Lemma 5.10 flaw forced weakening); EF lower bounds only for weaker semantic/
tree-like fragments; circuit bounds only for larger classes (NE, E^prMA/1) or win-win
disjunctions; Pich-Santhanam (JACM 73(2), 2026) treats E-hardness as an assumption and
says "we seem very far from establishing these conjectures."

Homological P!=NP preprint arXiv 2510.17829: v2 silently dropped the "formally verified
in Lean 4" claim and renamed; no repo/code (GitHub 404); named expert refutation (Baez)
of load-bearing theorems and the undefined "computational topology"; OpenAlex not
accepted/published, 0 citations/reviews; local lineage found Thm 4.1 begs the question.
Not withdrawn but not validated — no receipt.

Solver's Paradox arXiv 2511.14665: author's v2 WITHDRAWS v1's P vs NP structural
obstruction and concedes the construction relativizes; v2 survives as a Rocq-mechanized
purely syntactic diagonal/certification hierarchy explicitly NOT separating SAT from a
resource-bounded class. Rocq receipts certify diagonal statements, not P vs NP.

constructs_set_A = false, crosses_to_P_vs_NP = false. No ground-certified receipt.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
