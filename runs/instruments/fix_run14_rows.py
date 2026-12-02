from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')
anchor = '"a molecular construction yielding an explicit NP-verifiable A or realized sampling gap"],\n'
rows = anchor + \
 '    ["Neuroscience / cognitive architectures (Franco et al; Aimone-Parekh; Kwisthout-van Rooij; Cogitate adversarial collaboration; Wendin; Assembly Calculus; tractable cognition; Bruck-Goodman)","P vs NP enters as conjecture, working assumption or conditional implication; NP-hardness with FPT escapes; adversarial collaboration is a METHOD analogy; no verifier set","no explicit NP-verifiable A; no crossing; complexity vocabulary licenses analogy/mechanism only","a neural architecture constructing an NP-verifiable A with EF bridge or a receipted Boolean separation"],\n' + \
 '    ["Robotics / control originals (Wiener cybernetics; Wiener filter; Kalman-Bucy; LQG separation; Pontryagin; H-infinity; motion planning)","feedback, estimation and continuous optimization; separation principle is structural, not half-Levin; motion-planning hardness imported INTO configuration spaces, never inverted to SAT","no explicit NP-verifiable A; no ell-gap; no crossing; gap metric here is plant distance","a control/robotics original yielding an explicit NP-verifiable A or receipted Boolean separation"],\n'
print('found', anchor in s)
s = s.replace(anchor, rows, 1)
p.write_text(s, encoding='utf-8')
