from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 144 - ALTERNATION AS THE SOURCE OF RECURSION AND RANDOMNESS (2026-11-29)
Fig 13's lockstep lines are mined as rooms. Governing lines re-opened verbatim:
 - Fig 13 :28 "They alternate, and the alternation is where both the recursion and the randomness come from."
 - Fig 13 :29-32 "each step acts on one kind and yields the other, and every link in the chain is changed by
   the link before it. That alternation is the recursion. And because each turn leaves a remainder (the residual)
   that re-enters the next, it is also where the randomness comes from: a remainder compounding through a chain
   that amplifies is chaos, and the detail a crossing discards reappears above it as noise."
 - Fig 13 :33-34 "Neither kind generates anything alone... within a kind the members are distinct too, which
   is what makes them separate frames."
Derived SHAPE: test where recursion and randomness arise from alternation plus a re-entering remainder, and
where discarded detail reappears as noise at a higher level. Four differing rooms (census-clean):
 - chaotic amplification of a compounding residual (sensitive dependence, Lyapunov exponents, the logistic map);
 - deterministic pseudorandomness from iteration (PRGs, iterated maps, chaos-based generators and their predictability);
 - recursion from alternation of two kinds (state/structure alternation, rewrite systems and L-systems);
 - coarse graining and renormalization (discarded detail reappearing as noise, entropy production).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 144 stamped')
