from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an epidemiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''an epidemiology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computational musicology / music theory originals (Schenkerian Ursatz analysis; pitch-class set theory mod 12; algorithmic composition heuristic optimization; MIDI event protocol; Chowning FM synthesis; music information retrieval)\",\"pitch-class sets are mod-12 note collections, not SAT truth-table anticheckers; algorithmic composition is combinatorial optimization by heuristics; FM synthesis is Bessel-function signal processing; MIR is feature extraction plus ML\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; the only SAT source is Cook-Levin with BGS oracle A\",\"a musicology result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. belief-revision/computational-law/decision-theory/epidemiology, PH-level and oracle-relative only) = NO unconditional receipt;'
new = 'all imported closures (incl. musicology, mod-12 sets not SAT sets) = NO unconditional receipt;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 27, part 4: computational musicology / music theory (2026-11-29)

Opened Schenkerian analysis, pitch-class set theory, algorithmic composition,
MIDI, Chowning FM synthesis and music information retrieval. Pitch-class sets are
mod-12 note collections, not SAT truth-table anticheckers; algorithmic composition
is heuristic combinatorial optimization; FM synthesis is Bessel-function signal
processing; MIR is feature extraction plus ML. No explicit NP-verifiable A, no
ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a musicology result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
