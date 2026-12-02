from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'a hinge-loss result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Curiosity RL originals (Schmidhuber 1990 2010 learning progress fun intrinsic reward progress zero white noise; Pathak 1705.05363 curiosity prediction error feature space inverse dynamics ignores aspects cannot affect agent; Bellemare 1606.01868 count based pseudo count density intrinsic reward never repeating random states keep novelty; Burda 1808.04355 large scale noisy TV source stochasticity agent rewards itself no progress highest entropy attractor; RND 1810.12894 fixed random network target permanently novel no ground link task success; Pathak disagreement 1906.04161 epistemic ensemble variance collapses aleatoric raw error stays high alarm decays check never decays trap; aleatoric uncertainty 2102.04399 epistemic aleatoric anticheck subtract predicted variance RND ensemble fail robust must demonstrated)',
        'manufactured gradient useful when quantity anchored outside drive can fall learning progress zero noise disagreement collapse counts spent trap self referential non extinguishing noisy TV entropy attractor fixed random target curiosity metric as progress reversers novelty rewards noise information gain maximized randomness curiosity metric reported progress',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; RL filters',
        'a curiosity-RL result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Output versus outcome originals (Goodhart 1975 Strathern 1997 measure becomes target ceases good measure regularity collapses control pressure; Campbell 1979 quantitative indicator corruption distorts process; Manheim Garrabrant 1803.04585 regressional extremal causal metric manipulation adversarial cobra raising M leaves G flat symbol A permissible region not antichecker; Koltun Hafner 2102.03234 h index correlation awards declined proxy decays target; DORA 2012 do not use JIF surrogate individual quality hiring promotion funding; Leiden manifesto 2015 metrics data not expert judgement quality procedures damage system; Ioannidis 2005 findings measure prevailing bias many teams positive results; SLOC Atkinson minus 2000 lines six times faster functionality less correlated with LOC)',
        'throughput mistaken achievement metric produced same machinery certifies report downstream machine can raise without outside change third guard checks newness ground record accepted terms not already there independent machine count mints reversers count mints not accepted terms dashboard feeds machine milestone output volume',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; A permissible region not antichecker',
        'an output-versus-outcome result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Novelty search and quality diversity originals (Lehman Stanley novelty search objective less divergent search; MAP Elites quality diversity innovation engines archive niches behavior diversity; search for interestingness no objective; novelty relative archive not world; archive size reported achievement)',
        'divergent search finds matters vs accumulate variety artifact milestone distinction reversers novelty distance authored archive behavior novelty ignores goal archive size as achievement',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; evolutionary filters',
        'a novelty-search result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Large and compressible originals (Rissanen MDL math 0406077 two part code L D min H L H plus L D H; MDL Wikipedia 510 heads coin best fit loses once hypothesis paid overfitting; logical depth Bennett 1988 time compute string program near shortest compressible yet costly random large shallow; effective complexity Gell Mann Lloyd discount random remainder noise not complexity; Langton 1990 edge chaos phase transition information transmission storage modification optimal critical; Mora Bialek 1012.2242 models poised critical point data derived; Chen Jin Santhanam Williams 2203.14379 no constructive separations detecting high t time Kolmogorov complexity unconditionally even proved gap not explicit; Pich Santhanam feasible anticheckers open conditional)',
        'joint MDL quantity gap large real per slot mass and compressible term cost plus leftover beats old unexplained length one condition without other fails noise large not reducible overfit reducible not genuine reduction criticality between order no gap and chaos incompressible same quantity test scores frame cannot score itself reversers inflate noise overfit occasion optimize proxy',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; anticheckers conditional proved gaps need not constructive',
        'a large-compressible-gap result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
]

for i, fields in enumerate(rows):
    for f in fields:
        assert Q not in f, 'embedded double-quote in row %d' % i
        assert chr(39) not in f, 'embedded apostrophe in row %d' % i

lines = []
for i, fields in enumerate(rows):
    line = '    [' + ','.join(Q + f + Q for f in fields) + ']'
    if i < len(rows) - 1:
        line += ','
    lines.append(line)
insert_text = ',' + NL + NL.join(lines)
s = s[:ins] + insert_text + s[ins:]
p.write_text(s, encoding='utf-8')
print('html rows inserted: 4')

svg = Path(r'C:\Users\Admin\Desktop\decode\problem_space_graph.svg')
v = svg.read_text(encoding='utf-8')
old = 'live mass is the signed positive part of a per-slot residual, leftover may be greater than zero; conditional A only under NC1/feasible anticheckers'
new = 'live mass is the signed positive part of a per-slot residual, leftover may be greater than zero; + curiosity-RL/novelty-search/output-vs-outcome/large-compressible-gap: drive manufactures a gradient seeking a large compressible gap but its own output is not success, the third guard checks newness against ground; conditional A only under NC1/feasible anticheckers'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 152: the drive manufactures a gradient, not a milestone (30 Nov 2026)
Fig 5 :41-49 mined: when nothing is scoring, the drive seeks a large compressible gap, but its own output is
never a measure of success. Four differing rooms all close negative.
 - Curiosity RL: a manufactured gradient is useful only if its alarm can extinguish on ground (learning progress,
   ensemble disagreement); the trap is a self-referential non-extinguishing metric (noisy TV, entropy, fixed target).
 - Output vs outcome: a metric produced by the same machinery it certifies can rise without anything new; the
   third guard checks newness against a ground record, not the machine's own count.
 - Novelty search: divergent variety vs milestone; novelty relative to an archive, not the world.
 - Large and compressible: the joint MDL quantity — real per-slot mass plus a term whose cost and leftover beat
   the old unexplained length; one half alone fails (noise, overfitting, proxy mismatch).
Derived: the drive's target must be the same quantity the acceptance test scores, arbitrated by ground.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 152 CLOSED with four WATSON-derived manufactured-gradient rooms (curiosity RL / novelty search / output-vs-outcome / large-compressible gap):
  - CURIOSITY RL: the manufactured gradient is useful only when the differentiated quantity is anchored outside
    the drive and can fall — Schmidhuber's learning progress hits zero on white noise, inverse-dynamics features
    restrict the residual to agent-affectable consequences, ensemble disagreement collapses on aleatoric transitions.
    The trap is a self-referential, non-extinguishing metric (noisy TV makes entropy the attractor; RND's fixed random
    target makes noise permanently novel; a curiosity curve reported as progress). Reversers novelty rewards noise,
    information gain maximized by randomness, curiosity metric reported as progress.
  - OUTPUT VS OUTCOME: throughput is mistaken for achievement when the metric is produced by the same machinery it
    certifies — Goodhart's collapse under control, Campbell's corruption pressure, h-index/JIF decay once targeted,
    Ioannidis's findings measuring prevailing bias, SLOC/Atkinson's -2000 lines for a real speedup. The third guard
    checks newness against a ground record (accepted terms not already there), independent of the emitting machine.
    Reversers counting mints rather than accepted terms, activity dashboard feeding its own machine, output volume as milestone.
  - NOVELTY SEARCH: divergent search and quality-diversity accumulate variety; a novel artifact must be separated
    from a milestone. Reversers novelty distance authored from the archive, behavior novelty ignoring the goal,
    archive size reported as achievement. Novelty is relative to atoms, not to the world.
  - LARGE AND COMPRESSIBLE: the target is the joint MDL quantity — the gap must carry real per-slot mass AND be
    compressible by a term whose cost plus leftover beats the old unexplained length (two-part code, Rissanen).
    Logical depth and effective complexity corroborate that large and compressible are independent axes; criticality
    is the responsive region between order (no gap) and chaos (incompressible gap). The drive must seek the same
    quantity the test scores, since a frame cannot score itself with a quantity it also produces. Reversers inflate
    with noise, overfit one occasion, optimize a proxy the test never scores. Chen et al.: even proved gaps need not
    be constructive; feasible SAT anticheckers remain an open conditional object.
Derived: the drive manufactures a gradient by seeking a large compressible gap, but its own activity is not success;
the third guard checks newness against ground. No source constructs an explicit NP-verifiable antichecker set A over
SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts.
Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
