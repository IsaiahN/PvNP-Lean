p = r'C:\Users\Admin\Desktop\decode\literature_graph.html'
s = open(p, encoding='utf-8').read()
old = 'an actual adaptive Turing reduction to GapLearn[ell] at sigma=ell/polylog(ell) evading coAM barrier and cubic blowup"]\n  ]));'
new = 'an actual adaptive Turing reduction to GapLearn[ell] at sigma=ell/polylog(ell) evading coAM barrier and cubic blowup"],\n    ["SAT certificate engineering (DRAT-trim; SAT Competition 2023; FRAT LMCS 18(2); cake_lpr; Buss-Thapen RAT- lower bound)","receipt = per-instance polynomial-time-checkable derivation log ending in empty clause; trust moved to verified checker","corroboration; per-instance only, NOT p-boundedness","a single proof system with polynomial-size receipts for all UNSAT (Cook-Reckhow p-boundedness) plus feasible interpolation"]\n  ]));'
print('found', old in s)
s = s.replace(old, new, 1)
open(p, 'w', encoding='utf-8', newline='').write(s)
