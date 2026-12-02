from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'a graphics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]\n  ]));'
newrow = '''a graphics result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"],
    ["Computer vision / image processing originals (Canny edge detection; Hough transform voting; Sobel operator; variational segmentation NP-hardness; image registration; SIFT Lowe 1999/2004; optical flow Horn-Schunck/Lucas-Kanade)\",\"local gradient/voting/regularization pipelines; the only complexity remark is that variational (Potts/Mumford-Shah) energy minimization is NP-hard in general; SIFT verification means geometric least-squares pose consistency, not NP verification\",\"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; hardness kept as classification\",\"a vision result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. interactive-proofs/ZK/social-choice/geometry/reversible-computing/graphics) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. interactive-proofs/ZK/social-choice/geometry/reversible-computing/graphics/vision) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 21, part 4: computer vision / image processing (2026-11-29)

Opened Canny edge detection, Hough transform, Sobel operator, image segmentation,
image registration, SIFT (Lowe 1999/2004) and optical flow (Horn-Schunck,
Lucas-Kanade). These are local gradient, voting and regularization pipelines;
the only complexity remark found is that variational (Potts/Mumford-Shah)
segmentation energy minimization is NP-hard in general. SIFT's 'verification'
means geometric least-squares pose consistency, not NP verification. No explicit
NP-verifiable A over SAT truth tables, no ell-gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
