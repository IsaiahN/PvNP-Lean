# Learning-theoretic estimators + representation stability: reference map

User-supplied bibliography (2026-12-22 session), provenance: USER-SUPPLIED,
arXiv IDs/DOIs from memory/search metadata in the supplying message —
verify before citation in formal records. Items opened by rooms get
upgraded grades in their own records; this file itself is a map, not evidence.

## 1. Learning-theoretic estimators (PAC / membership queries, TC0)

People: Kearns-Valiant (cryptographic hardness fence); Klivans-O'Donnell-
Servedio (learning halfspace functions); Servedio-Tan (nontrivial savings);
Sherstov (communication/discriminator LB); Malach (AR next-token predictors
simulate threshold circuits); Joshi et al. (AR linear-threshold, CoT vs E2E,
latent intermediates); Hatami-Hoza-Tal-Tell (HHTT FOCS21 PRG, already banked).

Key papers:
- Kearns & Valiant, JACM 1994: distribution-free learning of constant-depth
  threshold circuits breaks RSA/factoring Blum integers (the fence).
- Jackson, Klivans, Servedio, STOC 2002: learning beyond AC0 (polylog
  majority gates, quasipoly).
- Klivans, O'Donnell, Servedio, JCSS 2004: constant/polylog many halfspaces.
- Servedio & Tan, ITCS 2017 "What Circuit Classes Can Be Learned with
  Non-Trivial Savings?" — the 2^{n-n^Omega(1)} regime (our target shape).
- Agnostic membership-query follow-up 2023-2024 (exact title to verify).
- HHTT FOCS 2021 (banked dial_09).
- Malach arXiv:2309.06979 (2023); Joshi et al. 2025/26 AR linear-threshold
  CoT/E2E (arXiv:2611.35712 per supplier - verify ID).
- Nikhil Vyas PhD thesis MIT 2022 (#SAT algorithms / lower bounds).

Books: Kearns & Vazirani; Shalev-Shwartz & Ben-David; O'Donnell
"Analysis of Boolean Functions" (booleananalysis.org).

First test (supplier's framing): does a learning-with-nontrivial-savings
algorithm for depth-d THR imply CAPP for same class? Bridge: PAC hypothesis
h with small uniform error gives |Pr[f]-Pr[h]|<=eps; then estimate Pr[h]
efficiently — hypothesis class closed/evaluable enough? Also check known
sample-complexity lower bounds (e.g. 2^{Omega(2^t sqrt(n)/eps)}) vs
2^{n-n^delta} target.

## 2. Representation stability / border multiplicities (GCT)

People: Church-Ellenberg-Farb-Nagpal (FI-modules); Sam-Snowden (categorical
stability, twisted commutative algebras); Briand-Orellana-Rosas (reduced
Kronecker, stabilization bounds); Mulmuley-Sohoni (GCT); Bürgisser-
Ikenmeyer-Panova (no-occurrence fence); Landsberg-Manivel-Draisma.

Key papers:
- Church-Ellenberg-Farb, Duke 2015 (arXiv:1204.4533); CEFN Geom Topol 2014
  (arXiv:1210.1854).
- Sam & Snowden, Forum Math Sigma 2016 (arXiv:1502.00999).
- AIM survey "Representation stability" Putman-Sam-Speyer-Snowden 2016
  (arXiv:1506.01022) — canonical entry.
- Briand-Orellana-Rosas, J Algebra 2011 (reduced Kronecker stability,
  threshold n; arXiv:0908.1776 likely — verify); growth-rates follow-up.
- Murnaghan 1938 (original stabilization of g(lambda+n,mu+n,nu+n)).
- Bürgisser-Ikenmeyer-Panova, JAMS 2019 (arXiv:1606.02688 — note: our
  fetched body was arXiv family 1604.06431v3 per dial_31 record; verify
  which IDs correspond before citing).
- Mulmuley-Sohoni GCT I SIAM J Comput 2001; Mulmuley CACM 2012.
- Landsberg survey "Geometric complexity theory: a new approach to P vs NP".
- 2025 "Algebraic Obstructions and the Collapse of Elementary Structure in
  the Kronecker Problem" — tractable families, bounded oscillation /
  period-p stability, elementary formulas k<=4, algebraic obstructions
  k>=5 (verify exact title/arXiv via search).
- "All Kronecker coefficients are reduced Kronecker coefficients",
  Forum Math Pi 2024 (verify).
- "Deligne categories and reduced Kronecker coefficients" 2026 (verify).

Books: Fulton-Harris; James-Kerber; Sagan. No single FI textbook; AIM
survey + CEFN canonical.

Fence: BIP rules out occurrence obstructions; separations must be
multiplicity gaps / border multiplicity quantities.

First test (supplier's framing): classify our n=3,4 gap -> n=5,6 no-gap
sequence under Murnaghan/BOR stabilization (eventually constant/polynomial)
vs 2025 bounded-oscillation/period-p regime; if stabilizes to known formula,
gap is finite-prefix artifact; if oscillates, period + obstruction type is
the target. Also check border multiplicity (border rank circuits) vs
ordinary Kronecker (the border version is what GCT uses).

## 3. Rigidity / topological (honest mentions)
- Valiant MFCS 1977 rigidity; Lokam F&T TCS 2009 survey. Fence: rigidity
  LBs far from Omega(n^2/log n); no known implication to TC0 CAPP.
- Topological machinery live version = homological stability / FI-modules
  (already stratum 2). No standard topological TC0 lower-bound program;
  first census test would be a homological invariant of threshold-circuit
  varieties stabilizing to a multiplicity/rank gap.

## Corrections (user-supplied update, 2026-12-23 session)
- BIP full text IS open access: JAMS DOI 10.1090/jams/908; arXiv:1604.06431v3
  full 26pp text substitutes partial body. Occurrence impossible; multiplicity
  obstructions not ruled out.
- Servedio-Tan ITCS17 PDF public (Dagstuhl LIPIcs 2017.30). Agnostic follow-up
  identified: Karchmer arXiv:2311.06690 (PMLR 237:654-682, 2024), savings
  s(n)~n/(k+1) sublog-degree PTF/SYM+ (abstract-level, verify in opened text).
- 2025 "Algebraic Obstructions..." (Lee, arXiv:2511.22856) WITHDRAWN v3
  2025-12-20: proof explicitly not justified, NO PDF available. Regime-split
  match to our n=3,4 vs n=5,6 data is HYPOTHESIS ONLY, never evidence.
- arXiv:2611.35712 is NOT Joshi et al. (it is Minh Le looped transformers).
  Joshi et al. = arXiv:2503.07932 (CoT-observed vs latent, linear-threshold
  base classes). Follow-up Magen-Joshi-Vardi arXiv:2610.17283: single AR
  threshold neuron simulates poly TM + threshold circuits depth-independent.
- PRG seed LB: NO published Omega(n) seed lower bound for general TC0 found;
  HHTT tight vs known circuit LBs (Prop 4.11), no LB even size n^1.1 LTF.
  PRG stratum NOT closed by seed LB.
- Border multiplicity n=3 d>=2: NO peer-reviewed table found (BIP is
  occurrence-only; DIP arXiv:1901.04576 is Chow/Veronese setting not
  perm/det table; Zenodo claims not peer-reviewed). Compute directly or
  record missing.
- Route weighting (user): TC0 estimator ~55-60%, mint finishing ~25-30%
  if within one gate, proof/GCT ~10-15% only after border table shows
  stable gap. Sequence: mint_19 to next gate first, main loop TC0
  estimator, GCT sidecar after border table.

## TC0 estimator pipeline resources (user-supplied update 2)
Closest papers (verify IDs before citation):
- Chen-Williams CCC 2019 (LIPIcs 10.4230/LIPIcs.CCC.2019.19): THR<->MAJ
  equivalence - reformulate depth-d THR in MAJ basis first.
- Chen-Tal-Wang STOC 2026 (DOI 10.1145/3798129.3800802; ECCC TR26-039):
  depth-2 CAPP pipeline (already banked mint).
- HHTT FOCS 2021 (ECCC TR21-002): wire-bounded depth-d PRG.
- Nag ECCC TR26-167 (2026): wire-charged depth-d extension (Hamming-star/
  wire-charge line dial_11-12).
- Limaye-Srinivasan-Srinivasan MFCS 2025 (LIPIcs.MFCS.2025.67):
  probabilistic rank for degree-3 PTFs; open gap extending to arbitrary
  THR bottom gates; single 3-PTF nontrivial SAT unclear per supplier.
- Tamaki 2025 (Springer 10.1007/978-981-96-0668-9_20): exact #SAT depth-2
  subquadratic symmetric/threshold gates (stronger than CAPP testbed).
Framework: Williams 2011/2014 algorithmic method; Oliveira survey
ECCC TR13-117 (wisdom.weizmann.ac.il/~oded/oliveira.pdf).
Pipeline (CTW+Nag): random restriction (leave n-n^delta live) -> exact
residualization (remove const gates, scalar offset/column) -> multiscale
counting polynomials (inverse-poly accuracy) -> signed rectangular
multiplication (low-rank). Missing: single construction combining all
for arbitrary depth-d polynomial-size THR (Nag closest, wire-dependent).

## Lockstep cobble guess (user, 2026-12-23)
Wire-charged random restriction + exact residualization + multiscale
counting polynomials + signed rectangular multiplication + probabilistic-
rank bottom layer + weight-DP escape hatch. Sequence: (0) Chen-Williams
MAJ normalization; (1) pre-screen easy circuits -> exact weight-DP n+1
states (Tamaki exact #SAT depth-2 subquadratic = testbed); (2) wire-
charged restriction: leave n-n^delta live, charge by wires touching live
vars not gates/treewidth (Nag TR26-167 depth-two); (3) exact
residualization: remove const-0/1 bottom gates, advice -> scalar offset
per column, deterministic zero bad columns (global counting identity,
not per-level propagator — answers moment-recurrence constraint);
(4) multiscale counting polys inverse-poly accuracy + signed rectangular
multiplication of joint half-score lists (Peres noise stability +
Coppersmith rectangular multiplication; CTW depth-2 main source);
(5) probabilistic rank bottom layer for 3-PTF (Limaye MFCS25; general
THR bottom extension open); (6) HHTT PRG shortcut wire-bounded subclass.
Missing: arbitrary-depth composition theorem (all pieces depth-2 or
restricted; Nag depth-two wire-charged). Dial_46 tests assembly.

## Read-first order (supplier's list)
1. Servedio-Tan ITCS 2017. 2. Kearns-Valiant 1994. 3. HHTT FOCS 2021.
4. AIM survey arXiv:1506.01022. 5. Briand-Orellana-Rosas 2011.
6. BIP JAMS 2019. 7. 2025 Algebraic Obstructions paper.
