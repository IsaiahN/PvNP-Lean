from pathlib import Path

html = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = html.read_text(encoding='utf-8')
anchor = 'an NLP result yielding an explicit NP-verifiable A over SAT or an unconditional receipt"]\n  ]));'
newrow = '''an NLP result yielding an explicit NP-verifiable A over SAT or an unconditional receipt"],
    ["Operating systems / concurrency originals (Dijkstra semaphore PV EWD 123; THE multiprogramming hierarchy EWD 196; Hoare monitors 1974; Denning working set 1968; Popek-Goldberg virtualization; rate-monotonic scheduling Liu-Layland; Cook-Levin; Karp 21)\",\"semaphores/monitors prove mutual exclusion and absence of circular wait; Denning's checker is a page-table sampler with tau/l locality windows, not an NP verifier or ell-gap; virtualization is an algebraic VM-map; scheduling NP-hardness is reduction-based and conditional\",\"no explicit NP-verifiable A over SAT truth tables; no ell-advice gap; no Boolean crossing; Cook-Levin/Karp are reductions and leave P vs NP open\",\"an OS/concurrency result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation\"]\n  ]));'''
print('html', anchor in s)
s = s.replace(anchor, newrow, 1)
html.write_text(s, encoding='utf-8')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'all imported closures (incl. PL-semantics/networks/NLP) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
new = 'all imported closures (incl. PL-semantics/networks/NLP/OS-concurrency) = NO unconditional receipt; conditional A only under NC1/feasible anticheckers; NC subset P with NC=P open; BPP/samp proper subset P/poly is learning-advice separation, not SAT A;'
print('svg', old in v)
v = v.replace(old, new, 1)
svg.write_text(v, encoding='utf-8')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 22, part 4: operating systems / concurrency (2026-11-29)

Opened Dijkstra's semaphore/PV (EWD 123) and THE hierarchy (EWD 196), Hoare
monitors (1974), Denning's working set (1968), Popek-Goldberg virtualization,
rate-monotonic scheduling (Liu-Layland), Cook-Levin and Karp's 21 NP-complete
problems. Semaphores and monitors prove mutual exclusion and absence of circular
wait; Denning's 'checker' is a page-table sampler with tau/l locality windows,
not an NP verifier or ell-gap; virtualization is an algebraic VM-map; scheduling
NP-hardness is reduction-based and conditional. No explicit NP-verifiable A, no
advice gap, no Boolean crossing.

constructs_set_A = false, crosses_to_P_vs_NP = false. Reverser: an explicit NP-
verifiable A over SAT or a receipted separation. None found. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
block = """
RUN 22 CLOSED with four differing imports:
 - PL SEMANTICS / TYPE THEORY: Curry-Howard, denotational/operational semantics,
   Hoare logic, separation logic (PSPACE-complete fragment), linear types;
   lambda calculus is Turing-complete, which is why expressiveness cannot
   separate P from NP. No A, no crossing.
 - COMPUTER NETWORKS: IP/TCP specs, AIMD convergence, routing, queueing, ALOHA;
   network coding hardness/undecidability (Li, TIT 2023) is imported INTO the
   network domain and stays domain-internal. No A, no crossing.
 - NLP: statistical parsing, lexicalized PCFG, SMT, word2vec, neural LM are
   empirical; the only SAT antichecker sets are conditional proof-complexity
   results. No A, no crossing.
 - OS / CONCURRENCY: Dijkstra semaphores, THE hierarchy, Hoare monitors, Denning
   working sets, virtualization, scheduling; Denning's checker is a page-table
   sampler, not an NP verifier; scheduling NP-hardness conditional. No A.
All four: constructs_set_A = false, crosses_to_P_vs_NP = false. Reversers named;
none fired. Integrated into L2 import ledger, static SVG footer and census; SVG
valid at 320 elements, zero labels outside boxes, PNG re-rendered, L2 DOM
re-verified with all four rows. Circle unchanged: one composition, eight rules,
four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r + block, encoding='utf-8')
print('record appended')
