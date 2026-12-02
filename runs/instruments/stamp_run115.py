from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 115 - UNAUTHORED POOLS AND BOUNDARIES (WATSON DERIVED) (2026-11-29)
WATSON re-census from run 114 residual: the bound preference migrates to the choice of set,
estimand or control. Governing lines re-opened verbatim (Fig 10 :73-79):
 - "The residual selects the members, but only from what is available. A candidate set chosen by a
   participant is an authored room however well the selection is reasoned, so the pool must be
   unauthored first and examined second. Reverse the order and the stacking is the selection."
 - "a lottery / everyone who qualifies / a set assembled before the question existed / or the
   habitat itself, enumerated rather than composed."
Derived shape: mechanisms that fix WHO is in the comparison set before the question is known, and
reversers where the boundary is authored by a participant. Four new rooms (all zero in census):
 - eligibility and inclusion criteria (pre-specified eligibility, cohort selection, registry-based
   cohorts, inclusion criteria as the authorship boundary);
 - sampling frames and coverage (the frame that defines who can be selected, coverage bias,
   nonresponse and the difference between sample and population);
 - causal diagrams and backdoor adjustment (confounder, collider and selection structure as the
   explicit boundary of what may be conditioned on; who authors the diagram);
 - target trial emulation and transportability (specifying the target population and estimand before
   analysis; generalizability and external validity as boundary claims).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth
tables, realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 115 stamped')
