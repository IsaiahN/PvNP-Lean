# Loop settlement_dial_24: communication/Shannon routes opened + iEF candidate first test (PHP/F_repMaj dead by poly proofs; adversarial proof-search = counting)

Scope: Tier C frontier link + settlement-route diversity.
No P=NP/P!=NP claim. HEAD at start: dial_23 `037bba41`.
Provenance: FETCHED = page opened this room; SEARCH-TEXT =
search-return body text labelled per quote.

DECIDES: (1) communication-complexity and Shannon routes —
exact implication shapes to Route B or their gaps;
(2) iEF candidate family first test for the Arteche chain.
HOURS: opened-source pass (Wikipedia log-rank page + arXiv
abstracts fetched; KW/monotone/SETH labelled search-text);
one kernel build. PRIOR: dial_23 (proof-complexity/GCT/
monotone/SETH skeletons §29), dial_17 §3 (EF poly proofs
PHP/F_repMaj), dial_13 (adversarial family).

## 1. COMMUNICATION ROUTES (opened, gaps exact)

Karchmer–Wigderson (SEARCH-TEXT: "the communication
complexity of KW_f is exactly equal to the depth complexity
of f" for monotone formulas, ECCC TR17-129 snippet; KW90):
a communication lower bound for the KW game ⟺ monotone
formula depth lower bound. Landing grade: **monotone depth
only** — §30 `KwRouteHyp` concludes against the monotone
predicate; no general-circuit conclusion follows (monotone
gap, dial_23).
Log-rank (FETCHED, Wikipedia log-rank page, refs therein):
`D(f) ≥ log₂ rank(f)` trivially; conjecture
`D(f) = O((log rank f)^C)` open; best upper bound
Sudakov–Tomon `D(f) = O(rank f)` (2023); best lower bound
Göös–Pitassi–Watson `D(f) = Ω̃((log rank)²)` (2018);
approximate-rank randomized version disproved (2019).
Audit: even a proved log-rank bound is a *protocol* upper
bound direction; circuit-size implications run through
rank lower bounds for explicit matrices, which give
sign-rank/partition-number bounds, not SAT∉P/poly without
a further transfer (`LogRankRouteHyp.transfer`, named,
uninhabited). Exact gap: D(f) large ⇏ general circuit size
large (communication lower bounds are about protocols;
size lower bounds need the KW/monotone or rank-to-size
transfer, both restricted).
Sensitivity (FETCHED, Karthikeyan–Sinha–Patil survey
abstract, arXiv:1912.05406): "Hao Huang (2019) gave a very
succinct proof" of the sensitivity conjecture (sensitivity
polynomially bounded by degree/block sensitivity, resolving
the 30-year conjecture). Implication audit: sensitivity LB
⇒ degree/decision-tree hardness for that function; SAT's
own sensitivity is polynomial (each variable can matter on
few inputs? SAT evaluator sensitivity is O(n) trivially by
coordinate flips... the route needs a function related to
SAT with high sensitivity forcing large circuits — no such
transfer opened; §30 `SensitivityRouteHyp.transfer` named).
Shannon expansion: classical Lupanov upper bounds
(2^n/n) — direction is upper, no lower-bound implication
opened this round; recorded NOT-OPENED for any lower-bound
use (no quote relied on).

## 2. iEF FIRST TEST (Arteche chain candidate families)

Needed statement (exact, from dial_23 fetched abstract):
(i) superpolynomial iEF proof-size lower bound for the
circuit-lower-bound tautologies of a concrete function φ
hard on average for subexponential circuits; (ii) iEF
efficiently proves that average-case hardness (derandomization
assumption formalized in iEF). Conclusion shape:
#P ⊄ FP/poly ⇒ PSPACE ⊄ P/poly (§30 `IEFCandidateHyp`).
Candidate φ test (first ground test, executed):
- φ from PHP/F_repMaj-type counting (dial_17 §3): iEF
  inherits EF strength on these (EF poly proofs ⇒ iEF poly
  proofs, iEF extends EF): conjunct (i) **false** there —
  exact term: poly-size proofs (pairing symmetry for
  F_repMaj acceptance; Cook EF simulation for PHP).
- φ = average-case-hard function for subexp circuits
  (Arteche's `simLemmas` premise): existence itself is the
  derandomization hardness assumption — conjunct (ii) is
  conditional on it, and (i) for its circuit-LB tautologies
  has no opened lower bound (width/restriction arguments
  that work for Resolution/AC0-Frege stall at EF/iEF
  extension rule: extension variables break the width
  measure — candidate-internal stall statement, labelled).
- φ = random k-SAT tautologies: EF lower bounds open
  (dial_23 status carried); width arguments stall at the
  same extension step.
Disposition: **no candidate family passes the first test**:
families with tractable EF behaviour fail (i) by poly
proofs; families where (i) is plausible have no proof-search
bound (search = counting, dial_17 §3 term). Named fields
verbatim (§30): `IEFCandidateHyp.transfer` with premises
`efLB` (superpoly iEF size for the φ-tautology family) and
`derandHardness` (iEF-efficient average-case hardness
formalization). Checks: 1 FAIL (no instance); 2 FAIL
(Arteche conclusion needs both premises); 3 FAIL (opened
abstract gives implication, not premises); 4 n/a (no
estimator runtime claimed); 5 PASS (§30 skeleton).
Communication checks: KW PASS at monotone grade only;
log-rank/sensitivity transfers FAIL (named gaps above);
Shannon NOT-OPENED.

## DOPPLER

Cluster: comm/iEF terms. N_before 2 (communication routes
unopened; iEF candidate untested); N_after 2 (KW/log-rank
gap terms; efLB premise term) — contents sharpened, count
unchanged; net 0; zoom +1 (implication-direction audit);
error_named yes (log-rank best bounds quoted; poly EF proof
transfer term). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §30 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (135 incl. four new §30 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start/finish-check: dial_23 `037bba41`; our files only.
- Opened sources: Wikipedia log-rank page FETCHED (best UB
  Sudakov–Tomon O(rank) 2023, LB Göös–Pitassi–Watson
  Ω̃((log rank)²) 2018, randomized approx-version disproved
  2019); arXiv:1912.05406 abstract FETCHED (Huang 2019
  sensitivity resolution survey); KW depth=communication
  SEARCH-TEXT labelled. Simons/Landsberg PDF fetches failed
  (recorded dial_23, not relied on).
