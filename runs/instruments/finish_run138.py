from pathlib import Path

census = Path(r'C:\Users\Admin\Desktop\decode\THEOREM_CLASS_CENSUS.md')
c = census.read_text(encoding='utf-8')
c += """

## Automation run 138: which term is wrong — persistent and flat residual (WATSON derived) (2026-11-29)
Fig 5 :57-68 mined: candidates enumerable, refusal points at the term whose residual persists and does not
trend down (shrinking test read with opposite sign). Four differing rooms all close negative.
 - Persistent tests: a persistently failing test is a clear signal; quarantine aims refusal at the instrument,
   not the term it tests; rerun-until-pass, classifiers and effort-linked thresholds silence the residual.
 - Recurring incidents: tickets-resolved rises while the term's residual stays flat; fixes target the last
   report; absence of attention is mistaken for a vanishing residual.
 - Residual diagnostics: enumerable candidate terms (columns, RESET powers, discrepancies); persistence,
   not size, is the signal; with enough data any model can be rejected, which gives no address.
 - Anomaly persistence: persistent + non-trending + cross-frame licenses refusal; trending or single-instrument
   anomalies point at the measuring frame, not a term (OPERA, canals, pseudoreplication).
Derived: refuse an enumerable bound term by persistent residual and check the direction separately.
Reversers named; none fired as receipts. Circle unchanged.
"""
census.write_text(c, encoding='utf-8')
print('census appended')

record = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
r = record.read_text(encoding='utf-8')
r += """
RUN 138 CLOSED with four WATSON-derived refusal-selection rooms (persistent tests / recurring incidents / residual diagnostics / anomaly persistence):
  - PERSISTENT TESTS: "a persistently failing test is giving a clear signal" — a flat, non-shrinking residual
    indexed by slot, not a single red run or aggregate rate. Quarantine aims the refusal at the instrument
    instead of the term it tests (Google: could mask a real race condition; Microsoft: only suppress results;
    pytest: dangerous permanently). Reversers rerun-until-pass (10,000 reruns still missed flakes), outcome-trained
    flakiness classifiers, and thresholds that trend with effort.
  - RECURRING INCIDENTS: each repair acts on a report, not the term; tickets-resolved rises while the term's
    residual stays flat (94% of reopened bugs follow an incorrect patch; intermittent bugs closed after 12 quiet
    weeks; normalization of deviance turns a persistent anomaly into an accepted baseline). "Voice fails to scale"
    removes a term from the agenda because attention declined, not the residual. Absence of looking is not absence
    of a prediction-generating term.
  - RESIDUAL DIAGNOSTICS: candidates are enumerable — p columns of X (Cook's D_i splits outlier from leverage),
    RESET powers, posterior predictive discrepancies. Persistence, not size, is the signal (specification errors
    leave residuals normal with nonzero means). "With enough data any analyst can reject any model" — rejection
    gives no address. Reversers liked-term-only diagnostics, yardstick change (chi2_50 vs chi2_250-chi2_200 with
    same mean; Anscombe), non-enumerable models (d infinite).
  - ANOMALY PERSISTENCE: persistent + non-trending + cross-frame licenses refusal of a held term (X17 above 6 sigma
    across setups); trending-down or single-instrument or threshold-only points at the measuring frame (750 GeV,
    g-2, OPERA's 60 ns timing artifact, canals of Mars, pseudoreplication p=0.024 vs 0.12). Fig 5 :61-64: the term
    most worth refusing may not be in the library — point at the unmodelled frame or missing term.
Derived: enumerate bound terms, rank by persistent non-trending residual, refuse that term, and check the question's
direction separately. No source constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP. Reversers named; none fired as receipts. Circle unchanged:
one composition, eight rules, four open premises, no receipt. No P vs NP claim.
"""
record.write_text(r, encoding='utf-8')
print('record appended')
