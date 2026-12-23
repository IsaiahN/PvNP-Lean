# Loop settlement_dial_28: Fourier-growth route scoped (Tal AC0 tight; TC0 growth = Maj itself, superpoly transfer refused) + a=0 simulation equivalence closed loop

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_27 `08510ff1`, clean for our files.

DECIDES: (1) Fourier-growth implications for TC0 size —
exact opened bounds, growth computation on F_repMaj^d,
transfer exponent arithmetic; (2) a=0 simulation equivalence
scope (acceptance-value vs state simulation). HOURS:
opened-source fetches (Tal CCC'17 DROPS abstract; CSS CCC'16
abstract via Theory of Computing), FWHT growth computations
(recomputed); one kernel build (with in-room def/theorem fix).
PRIOR: dial_24 (log-rank/sensitivity), dial_23 (skeletons),
dial_26/27 (quantum estimator + simulation exponent).

## 1. FOURIER GROWTH: AC0 tight (Tal); TC0 growth is Maj itself — superpoly transfer refused by exact term

Opened implications (FETCHED abstracts):
- Tal, CCC 2017 (DROPS): "AC⁰ circuits on n variables with
  depth d and size m have at most 2^{−Ω(k/log^{d−1} m)} of
  their Fourier mass at level k or above... tight up to the
  constants" and improved k-wise independence fooling
  `r = O(log(m/ε))^{3d+3}`. This is an AC⁰ (no threshold
  gates) upper bound on growth.
- Chen–Santhanam–Srinivasan, CCC 2016 (Theory of Computing
  abstract FETCHED): "Parity on n bits has correlation at
  most n^{−ε_d} with depth-d threshold circuits which have
  at most n^{1+ε_d} wires" and Generalized Andreev
  correlation ≤ exp(−n^{ε_d}) at wires ≤ n^{1+ε_d} — the
  strongest opened TC0 size implication: superlinear *wires*
  at fixed depth for parity-type families, not superpoly
  size for SAT-class functions.
Growth computation on F_repMaj (Maj_n; recomputed FWHT):
level-1 L1 norm `L_{1,1}` = 2.707 (n=11), 3.142 (n=15)
(≈0.8√n); level-k L1 peaks mid-spectrum (n=15: k=7 value
15.710; L1,k^{1/k} decreases 3.142→0.901 over k=1..15).
IterMaj_2 (Maj₃∘Maj₃, n=9): L1 by level 2.250/2.438/1.688/
0.562/0.062 (k=1,3,5,7,9). Transfer arithmetic: any bound of
form "depth-d size-s TC0 ⇒ L_{1,k} ≤ (C·s^α)^k"-type is
saturated by Maj_n itself (depth 1, size n, L_{1,1}=Θ(√n)):
growth of F_repMaj forces only size ≥ Ω(n)-grade bounds,
never superpolynomial — exact failing term for the
growth→SepTC0 transfer: Maj_n is itself a size-n TC0 circuit
realizing the growth. CSS superlinear-wires bounds (above)
are the ceiling of opened TC0 Fourier implications:
wires n^{1+ε_d} for parity correlation — milestone grade
(wire-bounded contrapositive sits inside dial_09's class),
not SepTC0. §34 `FourierGrowthRouteHyp` binds
(growthLB → SepTC0) as the refused shape: its premise is
realizable by Maj_n at size n, so the transfer field cannot
yield superpoly conclusions — refused, with Tal/CSS quotes
as the exact opened bounds. Checks: 1 FAIL general (Maj
term); 2 FAIL (growth does not separate); 3 PASS for the
bounds themselves (opened), FAIL for the transfer;
4 n/a (no estimator runtime claimed); 5 PASS (§34 skeleton).

## 2. a=0 SIMULATION EQUIVALENCE: acceptance-simulation ≡ estimator (closed loop); state-simulation strictly stronger

Two simulation notions (exact scope):
(A) *Acceptance-value simulation*: classical computation of
Pr[C=1] (the AE output value) in shape time. By dial_16
web this is definitionally the estimator problem:
SepTC0Hyp ⇒ acceptance simulation trivially (estimator
output is the value); acceptance simulation ⇒ SepTC0Hyp
value-wise. Kernel direction dial_27
`sepTC0Hyp_of_quantumSim` (discharged modulo composed-shape
hypothesis `hfast`) + §34
`QuantumSimTransportHyp.transport` field form. **Closed
loop: a=0 acceptance simulation is SepTC0Hyp restated — no
independent route.**
(B) *State simulation*: classical simulation of the AE
output *distribution/state* (all amplitude information,
controlled-U applications). Strictly stronger: an estimator
for C gives acceptance values for C only, not joint
amplitudes for C's unitary powers/reflections; conversely
state simulation (a=0, log-additive overhead) ⇒ acceptance
simulation ⇒ estimator. Quantified gap: state simulation
must output Ω(2^n) amplitudes in general (statevector
lower bound by dimension counting: the AE unitary on n
qubits has 2^n amplitudes; any classical representation
supporting all measurement statistics needs 2^{Ω(n)} bits
in the worst case — candidate-internal dimension argument),
while acceptance simulation needs one real number. So:
**a=0 acceptance-simulation ⟺ estimator (closed, §34
transport field); a=0 state-simulation is sufficient but
strictly stronger (exponential output-size term), and no
opened theorem gives either at a=0 for TC0 circuits**
(dial_27: opened simulations are PSPACE/PP-grade).
Checks: 1 PASS-form for (A) equivalence (kernel §34 +
dial_27 composition); 2 FAIL as independent route (closed
loop, no new content); 3 FAIL ((B) a=0 simulation not
opened); 4 PASS-conditional by a=0 arithmetic (dial_27);
5 PASS (§34 fields). Named verbatim:
`QuantumSimTransportHyp.transport`, composed-shape
hypothesis `hfast` in `sepTC0Hyp_of_quantumSim`.

## DOPPLER

Cluster: growth/simulation terms. N_before 2 (Fourier
transfer viability; a=0 equivalence scope); N_after 2
(Maj-saturation term L_{1,1}=Θ(√n) at size n; acceptance-vs
-state simulation gap term) — contents sharpened to exact
terms; net 0; zoom +1 (growth exponent level);
error_named yes (Maj growth saturated at size n; 2^n
statevector term). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §34 append (attempt 2; attempt 1 failed on
  data-returning declaration stated as theorem
  (`quantumSimTransport_conditional` → def), fixed in-file).
  Warnings linter-only.
- Axioms: all `#print axioms` (149 incl. two new §34 prints)
  subsets of trio or none (`quantumSimTransport_conditional`
  trio via dial_27 construction); `sorryAx` none in final
  build; source grep `sorry|admit` no hits (pre-commit check).
- HEAD at start `08510ff1` (dial_27); finish-check tip in room
  report; our files only in this commit.
- Opened sources FETCHED this room: Tal CCC'17 DROPS abstract
  (verbatim Fourier-mass bound), Theory of Computing abstract
  (CSS CCC'16: parity correlation ≤ n^{−ε_d} at wires
  ≤ n^{1+ε_d}). Numerics: FWHT level-L1 spectra Maj_11/15,
  IterMaj_2 n=9 — scratch python in temp, recomputed.
