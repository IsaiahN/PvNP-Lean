from pathlib import Path

Q = chr(34)
NL = chr(10)

p = Path(r'C:\Users\Admin\Desktop\decode\literature_graph.html')
s = p.read_text(encoding='utf-8')

sep = 'an aggregation-paradox result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation'
idx = s.rfind(sep)
assert idx > 0, 'anchor not found'
ins = idx + len(sep) + 2
assert s[ins-2:ins] == Q + ']', repr(s[ins-2:ins])

rows = [
    [
        'Sensor saturation dynamic range and clipping originals (snapshot compressive imaging under saturation arXiv 2501.11869 saturated observation nonlinear thresholded retains partial information inequality y_i greater equal T never equality imposing equality biases contrast missing bright details structured artifacts no clipping regime T greater equal B rho over 2 certifies absence by bound mask density can hide saturation; IEEE dynamic range full scale saturation upper validity boundary hysteresis aging noise floor shift both endpoints; Atlas engineering autoranging dead time event loss survival rating used linear range software scaling hides code bandwidth reduced event disappears recorded trace quiet while leak biomedical shock missed raw records and recovery tests anchor; Shafie 2009 CMOS partial charge transfer nonlinearity grows integration ratio short accumulation channel recovers; Goodhart RL 2310.09144 optimizing proxy beyond critical point decreases true objective; benchmark saturation MMLU above 90 percent while 6.49 percent items errors gap smaller benchmark defects held out split unauthored anchor)',
        'saturated channel many to one above threshold all ground values ceiling code derivative zero while ground moves ceiling and still ground observationally identical without unclipped witness certified bound second range overload record declared linear limit reversers ceiling as perfect clipped as truth range chosen saturation invisible',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; Goodhart and benchmark filters',
        'a sensor-saturation result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Aliasing and dropped transients originals (Nyquist Shannon any component above fs over 2 indistinguishable alias anti alias lowpass before sampling undersampling not generally reversible; Candes Romberg Tao 2004 robust uncertainty principles |T| spikes recovered convex programming from almost every frequency set O(|T| log N) nonlinear sampling theorem; Donoho compressed sensing directly measure part not thrown away sub Nyquist; Miskowicz send on delta 2010 oscillations steady state error not detected if within threshold periodic sized fastest change bursty under observed; Zanoli 2025 level crossing ECG lossy trade error samples energy hysteresis; Jiang 2015 interferometric radio transient long integration averages ON with OFF transient missed timescale filtering 2D 1D sparse wavelet CS; Wimalajeewa Varshney 2017 compressed covariance detector no noise knowledge threshold absence full record not absence evidence; ECCC TR23-199 anticheckers conditional)',
        'ground transient real channel sampling map anti alias lowpass periodic lattice integration pooling decays it burst between ticks sample sequence identical no event reverser no sample showed it equals did not happen converts channel limit ground verdict readability event driven triggers incoherent sparse l1 TV recovery compressed statistic explicit witness channel',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; ECCC anticheckers conditional',
        'an aliasing result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Stale percepts and latency originals (Age of Information survey 2007.08564 delta t minus u t channel freshness process state estimation error not necessarily function AoI; 1608.08622 Xhat t equals X t minus delta t variance alpha delta under independent sampling; 2002.04648 information freshness status changes for periodic ground evolution Phi n zero while age grows AoI cannot measure freshness non stationary GAoI affine not delay; OOSM particle filtering 1009.4409 delay tolerant informative uninformative discarded compute constraint; weighted information filtering 2009.02659 optimal update unaffected acquisition times if actual validity time known; tracking 2106.04898 retrodiction to OOS timestamp then update; Smith predictor frontiers 2022 virtual signal anticipate output eliminate delay nominal case no plant model mismatch delayed response unavoidable disturbances; NCS survey 2020 delay shared band limited channel between plant controller stability margin engineering not plant dynamics)',
        'controller receives y t minus d acts t discrepancy channel produced ground continued credited plant correct adjoint retrodict validity ground time not arrival channel time age can be zero ground change reversers predictor fabricates present from stale nominal delay hidden plant model z power minus d AoI promoted state',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; complexity vocabulary in separate meta complexity corpus',
        'a stale-percept result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
    ],
    [
        'Failure detectors and telemetry loss originals (Chandra Toueg 1996 JACM 43 2 completeness accuracy suspicion local timeout last q alive delta_p q ticks output hint not verdict; FLP 1985 impossible tell died or running very slowly no assumptions relative speeds message delay timeouts cannot used cannot postulate death detection; Cornell heartbeat partitionable networks crashes lossy links timeout free channel exists; Harvard FLP 2026 other servers cannot distinguish failure arbitrary delay even after 10000000 attempts patience threshold not epistemic status; Harvard failure detectors fancy name timeouts many failure kinds one observable effect one direction partition correct failed disagree; Yale Aspnes output merely hint strong completeness paranoid suspects everybody threshold twice max round trip; CAP MathWorld partition side cannot distinguish execution write never occurred; Brewer CAP distilled elapsed time not channel discriminator contradiction informational same local history different answers partial synchrony added timing assumptions not ground certification)',
        'no event and no signal same local trace single channel cannot separate needs second independent channel quorum external watchdog honest output lost touch timeout observer patience calibrated own delays suspicion hint not verdict reversers accuracy own timing assumptions heartbeat shared with monitored emitted app hung partition read crash crash read partition',
        'no explicit NP-verifiable A over SAT truth tables; no ell-gap; no Boolean crossing; FLP and CAP not complexity separations',
        'a failure-detector result yielding an explicit NP-verifiable A over SAT or a receipted Boolean separation',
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
old = 'residual measured per slot never a global number, unreadable is not absent, masking projects away live mass; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
new = 'residual measured per slot never a global number, unreadable is not absent, masking projects away live mass; + saturation/aliasing/stale-percept/failure-detection: ground does not decay, channel does, lost touch is not a verdict; conditional A only under NC1/feasible anticheckers (arXiv 1706.04582 and Pich-Santhanam true flags downgraded to filters);'
assert old in v, 'svg footer not found'
svg.write_text(v.replace(old, new, 1), encoding='utf-8')
print('svg updated')

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 134: the channel decays, not the ground (WATSON derived) (2026-11-29)
Fig 10 seam/channel lines mined for the first time: stale percepts, dropped transients, saturated
metrics, pooled readings; the output is not a verdict, it is you have lost touch. Four differing rooms
all close negative.
 - Saturation: ceiling and still ground are observationally identical without an unclipped witness;
   a clipped sample carries only an inequality, never equality.
 - Aliasing: an anti-alias filter or periodic sampler deletes a real transient; silence is not absence;
   sparse recovery changes the channel, not the ground.
 - Stale percepts: AoI is channel-side and can grow while ground is unchanged; retrodict to validity time;
   Smith predictors fabricate a present from stale data (nominal only).
 - Failure detectors: FLP — silence is death-or-slowness; a timeout is patience, not a ground verdict.
Derived: a missing residual is channel failure, not ground change; keep the anchor reachable.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 134 CLOSED with four WATSON-derived channel-decay rooms (saturation / aliasing / stale percepts / failure detectors):
  - SATURATION: a saturated channel is many-to-one (above T every ground value returns the ceiling code);
    a clipped observation is an inequality y>=T, never equality. Ceiling and still ground are identical
    without an unclipped witness (certified bound, second range, overload record, declared linear limit).
    Reversers ceiling-as-perfect (MMLU >90% with ~6.49% defective items), clipped-as-true, range chosen
    so overload is invisible; Goodhart proxy at ceiling.
  - ALIASING: the anti-alias lowpass attenuates the transient before a sample exists; a burst between ticks
    leaves the sequence identical to no-event. "No sample showed it" as "it did not happen" is the reverser.
    Readability via level-crossing triggers, incoherent sparse l1/TV recovery (Candes-Romberg-Tao),
    compressed-statistic detection, and an explicit witness channel — changes to the channel, not the ground.
  - STALE PERCEPTS: AoI is channel-side, can grow while ground is unchanged (periodic evolution Phi(n)=0);
    "state estimation error is not necessarily a function of the AoI." Correct adjoint is retrodiction to
    the measurement's validity stamp, not arrival time. Smith predictor fabricates a virtual present from
    stale output, nominal only; delay hidden in z^{-d} turns channel fact into ground verdict.
  - FAILURE DETECTORS: FLP — impossible to tell death from slowness, timeouts cannot be used; CAP shows the
    partition-side local history is identical for write and no-write. A timeout is observer patience calibrated
    from its own delays; the detector's output is a hint, not a verdict. Reversers accuracy by own timing
    assumptions, heartbeat shared with the monitored process, partition/crash conflation.
Derived: a missing residual is channel failure, not ground change; "you have lost touch" is not a verdict,
and the instruction is keep the anchor reachable. No source constructs an explicit NP-verifiable antichecker
set A over SAT truth tables, realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired
as receipts. Circle unchanged: one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
