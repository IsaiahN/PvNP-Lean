from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 159 - BRING A CHARACTERISED RESIDUAL, NEVER THE SOURCE (30 Nov 2026)
Fig 10's handoff line is mined as a room. Governing lines re-opened verbatim:
 - Fig 10 :50-51 "Looking inside the frame it grades is how the seat stops being outside... Bring a
   characterised residual, never the source."
 - Fig 4 :22-26 "Only methods cross up. Only head starts come down... a recording carried upward looks
   like knowledge and is a description of one occasion."
 - Fig 1 :76-78 "the round trip... gap(x, (T_E o T_A)(x)). Measures what the coarser description cannot hold."
Derived SHAPE: across a seam, the seat carries a described gap (slot-indexed, with provenance and cost),
not the raw source that produced it; carrying the source lets the receiving frame read the interior it
is supposed to grade, and a recording is a description of one occasion, not a method. Test where fields
separate the residual from its source and where they leak the source under a residual label.
Four differing rooms (census-clean; low overlap between seats):
 - sufficient statistics and data summarisation (carry the statistic, not the sample);
 - federated learning and gradient sharing (gradients are not the raw data — but can leak it);
 - residual diagnostics and model criticism (carry the residual, not the dataset it came from);
 - differential privacy and synthetic data (release a characterised aggregate, never source records).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 159 stamped')
