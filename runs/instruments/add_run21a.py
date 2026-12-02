from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a bioinformatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a bioinformatics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computer graphics / rendering originals (Bresenham line; ray tracing PSPACE-hard/undecidable variants; rasterization; Phong shading; texture mapping; physically based rendering; volume rendering; rendering equation)\",\"integer rasterization and interpolation pipelines; ray-tracing decision problems are PSPACE-hard or undecidable for rational-linear-inequality scenes; the rendering equation is a Fredholm integral solved by Monte Carlo/path tracing\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; PSPACE-hardness stays in PSPACE\",\"a graphics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. interactive-proofs/ZK/social-choice/geometry/reversible-computing) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. interactive-proofs/ZK/social-choice/geometry/reversible-computing/graphics) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 21, part 2: computer graphics / rendering (2026-11-29)

Opened Bresenham's line algorithm, ray tracing, rasterization, Phong shading,
texture mapping, physically based rendering, volume rendering and the rendering
equation. Integer rasterization and interpolation pipelines are algorithmic;
ray-tracing decision problems are PSPACE-hard or undecidable for scenes given by
rational linear inequalities; the rendering equation is a Fredholm integral
equation solved by Monte Carlo/path tracing. No explicit NP-verifiable A over
SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: a graphics result
yielding an explicit NP-verifiable A over SAT or a receipted separation. None
found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
