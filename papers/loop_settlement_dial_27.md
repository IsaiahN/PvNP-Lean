# Loop settlement_dial_27: expanded-width measure collapses to unfolded size (restriction monotone, no independent LB) + quantum simulation exponent arithmetic

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_26 `f303e00e`, clean for our files.

DECIDES: (1) expanded-width measure for iEF derivations —
restriction lemma or collapse-to-size proof; (2) quantum-to-
classical simulation overhead exponent arithmetic and the
composed estimator conditional. HOURS: kernel definitions/
proofs (§33); opened-source pass (Bennett–Bernstein–Brassard–
Vazirani HTML fetched); one build (with in-room lemma-name
fix, receipts). PRIOR: dial_26 (width collapse example;
quantum route open), dial_24 (iEF candidates), dial_17 §3
(EF poly proofs PHP/F_repMaj).

## 1. EXPANDED WIDTH: restriction-monotone but collapses to unfolded size — no independent LB measure

Measure (kernel §33, definitions discharged): lines are
variable sets F ⊆ Fin n; substitution σ : Fin n → Finset (Fin n)
(extension definitions); expanded line = ⋃_{v∈F} σ(v)
(`expandedLine`); expanded width = max expanded card over
lines (`expandedWidth` foldr-max); unfolded size = Σ expanded
cards (`unfoldedSize`).
Theorems (DISCHARGED):
- `expandedWidth_le_unfoldedSize`: expanded width ≤ unfolded
  size (induction: max ≤ sum). Hence superpoly expanded-width
  lower bounds imply superpoly unfolded size — the measure
  adds nothing beyond size itself.
- `expandedLine_erase_mono`: restricting a variable (F ↦
  F.erase v) shrinks expansion (biUnion over subset), card
  monotone — restriction lemma holds for expanded width.
Stall pinpointed exactly: width-to-size conversion is the
missing step and it is false in the needed form: written
proofs use extension variables to keep *written* size poly
while unfolded size blows up (nested extensions: unfolded
size can be exponential in written steps — each extension
substitutes a set that may itself mention earlier extension
vars; distinct-var width saturates at n but unfolded *tree*
size doubles per nesting level). Conversely small expanded
width does not bound written proof length below anything
useful either (width ≤ unfoldedSize ≤ writtenSize ·
max-expansion — no bound). So: expanded-width LB ⇒ unfolded-
size LB (trivially, by the proved inequality) ⇒ written-size
LB only if unfolding blowup is polynomially controlled,
which extension nesting defeats (dial_26 example: written
width 1, expanded width arbitrary |F| — here: written size
1 line vs unfolded size |F| lines-vars arbitrary given n
fixed... in scaling terms: nested extensions give
unfolded/written ratio 2^{Ω(steps)}). Verdict: **expanded-
width route DEAD as an independent measure**: it is
restriction-monotone (proved) but collapses to unfolded size
(proved ≤), and unfolded size is not controlled by written
size under nested extensions (exact blowup term above).
PHP/F_repMaj remain poly-proof witnesses (dial_16/17):
their iEF derivations have small unfolded size too, so no
width variant resurrects them. Checks: 1 PASS-form
(measure+restriction lemma kernel-proved); 2 FAIL as LB
route (collapse theorem); 3 FAIL (no opened expanded-width
LB theorem; Krajíček iEF designed around this — dial_24
carried); 4 n/a; 5 PASS (§33 definitions/theorems).

## 2. QUANTUM SIMULATION TRANSFER: exponent arithmetic (a=1 threshold exact)

Opened simulation theorems (FETCHED Bennett–Bernstein–
Brassard–Vazirani, quant-ph/9701001 HTML): "Bernstein and
Vazirani proved BPP ⊆ BQP ⊆ PSPACE" (abstract/intro
verbatim); simulation overhead discussion (Feynman passage:
"simulation overhead that is exponential in the size of the
system and the simulated time" for naive simulation).
Exponent arithmetic for the estimator composition:
quantum estimator runtime R_q = 2^{n−n^δ} gates (dial_26
shape, ε=o(1) amplitude estimation). Classical simulation
with overhead `simTime t ≤ t^{a+1}+t` (§33 field
`MissingLemma_QuantumSimulationHyp.bound`):
- a=0: simTime ≤ 2t ⇒ classical time ≤ 2^{n−n^δ+1} — fits
  Tc0RuntimeShape with δ′<δ eventually (log-additive) ✓.
- a≥1: simTime ≈ t^{a+1} ⇒ log₂time ≈ (a+1)(n−n^δ) ≫
  n−n^{δ′} for every δ′ (exponent multiplied — dial_18 M8
  arithmetic verbatim, n=10⁶ a=1: 1.998·10⁶ vs budget ~10⁶).
Opened simulations give: BQP⊆PSPACE (space-poly, time
exponential via path counting — in §33 form this is
simTime t = 2^{O(t)}-scale, worse than any finite a on the
t^{a+1} scale for the estimator's t=2^{n−n^δ}: log₂time =
2^{n−n^δ} doubly exponential) and BQP⊆PP (search-text
dial_26: PP counting simulation poly in t *in the PP model*,
but PP→NTIME/deterministic conversion is the unopened step:
PP-time poly(t) does not give NTIME[poly(t)] deterministically
— PP is counting classes, Williams diagonalization needs
NTIME hierarchy). So the composed skeleton
(`sepTC0Hyp_of_quantumSim` §33: quantum estimator +
simulation field + composed-shape hypothesis ⇒ SepTC0Hyp,
DISCHARGED construction modulo `hfast` shape hypothesis)
stands exactly conditional on: simulation with a=0 form
(or PP-time hierarchy theorem at a=1 in NTIME with the
exponent (a+1)(n−n^δ) fitting — impossible for a≥1 by the
arithmetic above). Checks: 1 FAIL unconditional (a=0 NTIME
simulation of BQTIME[2^{n−n^δ}] not opened; PP route lands
in PP-time not NTIME); 2 PASS-conditional (composition
kernel theorem §33); 3 FAIL (opened: BQP⊆PSPACE/PP only);
4 FAIL/PASS by a-value arithmetic above; 5 PASS (§33).
Named fields verbatim: `MissingLemma_QuantumSimulationHyp.bound`
(with `a` parameter: a=0 needed, a≥1 breaks exponent),
composed-shape hypothesis `hfast` in
`sepTC0Hyp_of_quantumSim`. No P=NP/P!=NP claim.

## DOPPLER

Cluster: width/simulation terms. N_before 2
(expanded-width viability; quantum simulation exponent);
N_after 2 (collapse-to-unfolded-size term; a-threshold term)
— contents sharpened to proved bounds; net 0; zoom +1
(measure invariance level); error_named yes (max≤sum
collapse; (a+1)(n−n^δ) exponent multiplication exact).
ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §33 append (attempt 2; attempt 1 failed on
  Finset.biUnion_subset_biUnion_left unknown constant —
  corrected to biUnion_subset_biUnion_of_subset_left with
  explicit σ argument, fixed in-file). Warnings linter-only.
- Axioms: all `#print axioms` (147 incl. four new §33 prints)
  subsets of trio or none (`quantumSimulation_conditional`
  propext only); `sorryAx` none in final build; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `f303e00e` (dial_26); sister tip `dac18fdf`
  at finish-check; our files only in this commit.
- Opened sources FETCHED this room: Bennett–Bernstein–
  Brassard–Vazirani quant-ph/9701001 HTML (BPP⊆BQP⊆PSPACE
  verbatim in intro). BV journal PDF fetch FAILED (recorded;
  arXiv HTML used). No new numerics (exponent arithmetic
  analytic, dial_18 table carried).
