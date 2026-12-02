from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an automata original constructing an input-dependent NP-verifiable A or a Boolean separation"]\n  ]));'
row = 'an automata original constructing an input-dependent NP-verifiable A or a Boolean separation"],\n' + \
 '    ["Game theory / economics originals (von Neumann minimax; Nash; Arrow-Debreu; PPAD/TFNP; Yannakakis; Yao principle; Shapley; mechanism design)","min-max gives saddle points via LP duality, not NP-verifiable A; fixed-point existence (Nash/Arrow-Debreu) is non-algorithmic; PPAD/TFNP gives polynomially checkable total witnesses but cannot be NP-complete; Yao LP hard distributions fail succinctness","no explicit NP-verifiable antichecker set A; no crossing; derived second-equilibrium question is NP-complete but presupposes a known equilibrium","an LP/fixed-point construction yielding an explicit input-dependent NP-verifiable A with EF bridge"]\n  ]));'
print('html', anchor in s)
s = s.replace(anchor, row, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata) = no NP-verifiable A;'
if old not in v:
    old = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy) = no NP-verifiable A;'
new = 'all imported closures (incl. independence/AIT/classical-LB/SAT-engineering/extremal/tacit-knowledge/algorithms/category-topology/statistical-physics/automated-reasoning/cognitive-analogy/visualization/KR/history-philosophy/automata/game-theory) = no NP-verifiable A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 13, part 2: game theory / economics originals (2026-11-28)

Opened von Neumann minimax, Nash, Arrow-Debreu, PPAD/TFNP, Yannakakis, Yao's
principle, Shapley and mechanism design. Min-max gives saddle points via LP
duality; fixed-point existence (Nash, Arrow-Debreu) is non-algorithmic; PPAD/TFNP
gives polynomially checkable total witnesses but cannot be NP-complete. Yao's LP
hard distributions fail succinctness. No explicit NP-verifiable antichecker set A
and no crossing; the derived second-equilibrium question is NP-complete but
presupposes a known equilibrium.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an LP/fixed-point
construction yielding an explicit NP-verifiable A with EF bridge. None found.
Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')
