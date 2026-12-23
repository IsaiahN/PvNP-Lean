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

## Read-first order (supplier's list)
1. Servedio-Tan ITCS 2017. 2. Kearns-Valiant 1994. 3. HHTT FOCS 2021.
4. AIM survey arXiv:1506.01022. 5. Briand-Orellana-Rosas 2011.
6. BIP JAMS 2019. 7. 2025 Algebraic Obstructions paper.
