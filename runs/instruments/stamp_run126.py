from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 126 - CLEARING A MATCHED CANDIDATE BY INDEPENDENT EVIDENCE (2026-11-29)
Residual after run 125: matching travels a shape in effect terms and returns candidate frames, never
names or verdicts; a candidate must be cleared by an independent check. Governing lines re-opened verbatim:
 - Fig 2 :31-32 "Independence, between two frames, is how little they draw on the same evidence. Two
   people reading the same report are not two frames; two instruments pointed at the same thing are.
   Independence is what makes agreement mean something."
 - Fig 2 :33-34 "The anchor must not update. If it does... the anchor becomes another frame, everything
   drifts together, and the drift is coherent, which is why nobody notices."
 - Fig 2 :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you."
 - Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing
   frames share an evidence pool" and :42 "Buy independence in proportion to the cost of being wrong."
 - Fig 2 :45-47 "Frames range against the ground. They do not negotiate with it... A ground listed as
   one of the parties has already become a frame."
 - Fig 8 :31 "Neither answer tells you much about the other. Run them as two tracks, and never read one
   against the other."
Derived SHAPE: a candidate returned by a match is cleared only by agreement between frames that draw on
different evidence, against an anchor that does not move when either frame is pushed. Four differing
rooms (census-clean) test this:
 - multi-messenger astronomy (GW170817 gravitational wave plus gamma-ray and optical counterparts;
   independent detectors and different systematics; reversers shared calibration, common-mode error);
 - independent replication in metascience (Open Science Collaboration, Many Labs; independent labs,
   materials, preregistration; reversers shared protocols, publication bias, reanalysis by the same team);
 - inter-laboratory metrology and key comparisons (independent national laboratories measuring the same
   artifact against a traceable reference; reversers shared reference material, harmonized procedure);
 - cross-validation and out-of-sample testing (independent test sets; reversers leakage, tuning on the
   test set, multiple testing, a holdout drawn from the training distribution).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 126 stamped')
