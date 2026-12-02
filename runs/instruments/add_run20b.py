from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a voting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a voting result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computational geometry originals (Shamos-Hoey segment intersection; Bentley-Ottmann; Fortune Voronoi sweepline; Lipton-Tarjan planar separator; line arrangements k-levels; pseudoline stretchability)\",\"algorithms are input-size polynomial (O(n log n)); the letter A is a planar-separator side or a set of reals in an analogy; the arrangement k-level open complexity gap is combinatorial geometry, and pseudoline stretchability is existential-theory-of-the-reals/NP-hard\",\"no explicit NP-verifiable A over SAT truth tables; no ell-advice gap; no Boolean crossing; geometric hardness kept conditional\",\"a geometry result yielding an explicit NP-verifiable A over SAT or an ell-gap realization\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. interactive-proofs/ZK/social-choice) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. interactive-proofs/ZK/social-choice/geometry) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 20, part 2: computational geometry (2026-11-29)

Opened Shamos-Hoey geometric intersection, Bentley-Ottmann reporting/counting,
Fortune Voronoi sweepline, Lipton-Tarjan planar separator, line arrangements and
pseudoline stretchability. Algorithms are input-size polynomial (O(n log n));
the letter A is a planar-separator side or two sets of reals in an element-
uniqueness analogy; the arrangement k-level open complexity gap is combinatorial
geometry, and pseudoline stretchability is existential-theory-of-the-reals /
NP-hard. No explicit NP-verifiable A over SAT truth tables, no ell-advice gap,
no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or an ell-gap realization. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
