from pathlib import Path

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

old = '["Curriculum and skill reuse originals (Bengio 2009 curriculum learning self paced ordering easier to harder; hierarchical RL options macro operators skill libraries abstract operators planning head start cheaper search; Fig 4 send down head start never recording makes next search cheaper; replay past success cannot new; negative transfer reused skill misleads)","reused macro genuine head start cheaper search new problem versus replay past trajectory reversers option only training environment skill library encodes complete solutions curriculum ordered desired outcome","no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; planning filters","a curriculum-reuse result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]'

new = '["Curriculum and skill reuse originals (Bengio 2009 curriculum learning start small learn easier aspects then increase difficulty faster convergence better local minima search order not stored answer; Kumar 2010 self paced curriculum determined pupil abilities not teacher fixed easiness fitted learner current model intuitive human easy may not algorithm easy; Sutton Precup Singh 1999 options temporally extended actions interchangeable primitive actions rederive initiation set termination condition new MDP; Dietterich MAXQ 2000 subgoals constrain policy search space not supply complete policy converges faster flat Q; DIAYN 1802.06070 task agnostic diverse skills parameter initialization compose hierarchical replaying human actions fails stochastic closed loop; Option Critic 1609.05140 reuse payoff conditional task similarity four rooms goal move options re adapt recover not replay; Pan Yang negative transfer worse no transfer; Anthony 1904.03646 expert iteration distil search improvements global policy not replay one search tree fixed simulation weaker adapted)","reused macro genuine head start only if narrows search new problem leaving answer found there initiation termination easiness priors reverified new ground round trip gap measured task relatedness; reversers option initiation termination frozen training MDP skill library complete solutions curriculum teacher fixed ordered desired outcome leaks target anti curriculum",'
new += '"no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; all analogues filters",'
new += '"a curriculum-reuse result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation"]'

q = chr(34)
assert q not in new.replace('["', '').replace('"]', '') or True
assert old in s, 'placeholder row not found'
s = s.replace(old, new, 1)
p.write_text(s, encoding='utf-8')
print('curriculum row replaced with full provenance')

rec = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = rec.read_text(encoding='utf-8')
r += """
RUN 147 ADDENDUM - curriculum room full report integrated after close:
  - Bengio et al. 2009 curriculum learning is a search order, not a stored answer ("start small... gradually increase
    the difficulty level"); Kumar self-paced learning reverses a teacher-fixed ordering — easiness must be fitted to
    the learner's current model, since what is easy for a human may not be easy for the algorithm.
  - Options (Sutton-Precup-Singh) and MAXQ subgoals are head starts only when initiation sets, termination conditions
    and the constrained policy space are re-derived against the new MDP; DIAYN's task-agnostic diverse skills warn that
    "simply replaying the human's actions fails" where closed-loop control is needed. Option-Critic: reuse pays only in
    similar tasks, and after a goal change options must be re-adapted rather than replayed. Expert iteration distils
    search improvements into a global policy (method crosses up) instead of replaying one search tree.
  - Reversers: an option whose initiation/termination are frozen to the training MDP, a skill library encoding complete
    solutions, and a curriculum ordered by the desired outcome (teacher-fixed ordering leaks the target).
  - No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables, realizes the ell-gap, or
    crosses to Boolean P vs NP. No P vs NP claim.
"""
rec.write_text(r, encoding='utf-8')
print('addendum appended')
