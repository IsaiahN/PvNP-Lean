from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a microbiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a microbiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Phenomenology / existentialism originals (Husserl intentionality/epoché; Heidegger question of being temporality; Sartre existence precedes essence; Merleau-Ponty embodiment/perception; Kierkegaard inwardness/stages; Nietzsche perspectivism; Pich-Santhanam and Lean workbench outside closure)\",\"phenomenological/existential inquiry into origins, being, freedom, perception and value; no truth tables or verifiers; the only antichecker/ell-gap material (A^{SAT_n,n^k}_n, NP not in SIZE[n^ell], CC<-PC reversals) is OUTSIDE the closure and CONDITIONAL (S^1_2 feasibility + EF not p-bounded); Lean workbench explicitly open\",\"no explicit NP-verifiable A; no ell-gap; no Boolean crossing; philosophical reversal is not complexity reversal\",\"a phenomenology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + microbiology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + microbiology/phenomenology = NO premise discharged; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 44, part 4: phenomenology / existentialism (2026-11-29)

Opened Husserl's intentionality/epoché, Heidegger's question of being, Sartre's
"existence precedes essence," Merleau-Ponty's embodiment, Kierkegaard's inwardness and
Nietzsche's perspectivism. These are inquiries into origins, being, freedom, perception
and value; no truth tables or verifiers. The only antichecker/ell-gap material
(A^{SAT_n,n^k}_n, NP not in SIZE[n^ell], CC<-PC reversals) is outside the closure and
conditional (S^1_2 feasibility plus EF not p-bounded); a Lean workbench is explicitly
open. No explicit NP-verifiable A, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: the CC<-PC and
self-provability reversals are conditional, not receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
