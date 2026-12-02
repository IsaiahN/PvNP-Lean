from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 138 - WHICH TERM IS WRONG: PERSISTENT AND FLAT RESIDUAL (2026-11-29)
Fig 5's refusal-selection rule is mined as rooms. Governing lines re-opened verbatim:
 - Fig 5 :57-60 "WHICH TERM IS THE WRONG ONE... The candidates are ENUMERABLE rather than intuited: every
   term currently bound and generating a prediction is a candidate... And they rank by a quantity already
   recorded — a term whose residual PERSISTS AND DOES NOT TREND DOWN is the one to point the refusal at,
   which is the same shrinking test the selector already runs, read with the opposite sign."
 - Fig 5 :61-64 "THE TERM MOST WORTH REFUSING MAY NOT BE IN THE LIBRARY AT ALL... holds that shape as a
   PREFERENCE rather than as a term... Every check above runs on the MECHANISM and none runs on the DIRECTION
   OF THE QUESTION."
 - Fig 5 :65-68 "make the sought-for shape an ORDINARY TERM... rank by persistent-and-flat residual, and
   check the direction of the question separately, because this figure cannot see it."
Derived SHAPE: enumerate bound, prediction-generating terms; rank by residual that persists and does not
trend down (the shrinking test read with opposite sign); refuse that term — and check the direction of the
question separately, since it is not in the library. Four differing rooms (census-clean):
 - persistent test failures and flaky tests (a test that keeps failing after fixes vs a noisy test);
 - bug triage and recurring incidents (a defect whose recurrence does not decline after each repair);
 - statistical residual diagnostics and model criticism (which model term keeps being wrong);
 - scientific anomaly persistence (an anomaly that survives better instruments vs one that shrinks).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 138 stamped')
