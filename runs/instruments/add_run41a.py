from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a meteorology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a meteorology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Theology / philosophy of religion originals (Anselm-Descartes ontological argument; Aquinas Five Ways Summa; Paley teleological watchmaker; Kalam cosmological al-Ghazali-Craig; Kant moral argument/postulates; Plantinga modal; Gaunilo parody; Reverse Modal Ontological Argument)\",\"SHAPE CHECK: every 'proof' is a theological a priori/a posteriori demonstration of God's existence or its critique (SEP explicitly disambiguates Descartes' non-discursive intuition from computational proof); the only reversal is the Reverse Modal Ontological Argument (possibly God doesn't exist implies necessarily not), entirely inside theology; 'Complexity of the Question' is metaphysical explanatory complexity\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; proof is theological, not a certificate\",\"a theology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all closures + geology/sports/vet/meteorology = NO premise discharged; no SAT-A; no receipt;'
new = 'all closures + theology/metaphysics/architecture/performance = NO premise discharged; proof/worlds false friends; no SAT-A; no receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 41, part 1: theology / philosophy of religion (2026-11-29)

Opened Anselm-Descartes ontological arguments, Aquinas's Five Ways, Paley's
teleological watchmaker, the Kalām cosmological argument (al-Ghazali, Craig), Kant's
moral argument, Plantinga's modal argument, Gaunilo's parody and the Reverse Modal
Ontological Argument. SHAPE CHECK: every "proof" is a theological a priori/a
posteriori demonstration or its critique (the SEP explicitly disambiguates Descartes'
non-discursive intuition from computational proof); the only reversal is the Reverse
Modal Ontological Argument, entirely inside theology; "Complexity of the Question" is
metaphysical explanatory complexity. No explicit NP-verifiable A, no ell-gap, no
Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a theology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
