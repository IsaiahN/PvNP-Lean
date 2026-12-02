from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 151 - LIVE MASS AND THE LEFTOVER THAT MAY BE GREATER THAN ZERO (30 Nov 2026)
Fig 1's live-mass and leftover lines are mined as rooms. Governing lines re-opened verbatim:
 - Fig 1 :45-48 "R+_s / the live mass: The part of the residual on slot s that is positive: something
   happened there the prediction missed."
 - Fig 1 :49-59 "φ / a candidate term: A new predicate the system is considering adding to the library...
   |φ| / its cost: How much it costs to state φ, under a declared code. Charges the atoms and the bonds
   between them... |R|φ| / the leftover: How much residual remains once φ explains what it can. Also
   written left(R,φ). May be greater than zero."
Derived SHAPE: only the positive part of a slot's residual is live — negative or zero is not an occasion to
act — and after any candidate term explains what it can, the leftover may still be greater than zero. Test
where fields distinguish live positive signal from null, and where they wrongly declare the leftover zero.
Four differing rooms (census-clean):
 - exceedance / one-class and novelty detection (only positive deviation is an occasion to act);
 - surprise and prediction-error signalling (positive prediction error vs absence of error);
 - unexplained variance and model residuals (leftover after the term explains what it can);
 - loss residual and hinge loss (the positive part as the only live contribution, zero elsewhere).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 151 stamped')
