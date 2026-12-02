from pathlib import Path
p = Path(r'C:\Users\Admin\Desktop\decode\TETHER_VPVNP_TRANSFER_RECORD.md')
s = p.read_text(encoding='utf-8')
s += """

## AUTOMATION RUN 150 - THE RESIDUAL IS THE AIM, NOT ONLY THE ERROR (30 Nov 2026)
Fig 1's loop symbols are mined as rooms. Governing lines re-opened verbatim:
 - Fig 1 :18-21 "b / the belief: What the system takes to be the case before it acts... Not the observation."
 - Fig 1 :30-35 "o-prime / the observation: What actually happened... Γ(b,a) / the prediction: What the library
   says should happen, given belief b and action a."
 - Fig 1 :36-40 "R / the residual: The gap between prediction and observation. The central quantity: everything
   the system does is driven by it. It is the aim, not only the error signal, and it is always a slice."
Derived SHAPE: belief is not the observation; the prediction is a model output given belief and action, and the
residual between prediction and observation is what drives the system — an aim, not merely an error to null.
Test where fields treat the residual as the driver and where they collapse belief into observation or error into
a defect to be erased. Four differing rooms (census-clean):
 - forward/internal models in motor control (prediction from belief and action; efference copy);
 - Kalman filters and state estimation (belief as estimate, observation as measurement, residual as innovation);
 - active inference and expected free energy (residual as the aim driving action, not only error correction);
 - model-based RL and planning (prediction from a learned model; the residual as the object of exploration).
Each reports whether it constructs an explicit NP-verifiable antichecker set A over SAT truth tables,
realizes the ell-gap, or crosses to Boolean P vs NP, with provenance and reverser. Analogues are filters.
No claim assumed.
"""
p.write_text(s, encoding='utf-8')
print('run 150 stamped')
