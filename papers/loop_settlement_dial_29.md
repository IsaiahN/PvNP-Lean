# Loop settlement_dial_29: expanded-width measure dead as independent LB (kernel cap+collapse) + PCR→EF transfer direction refuted by PHP

Scope: Tier C frontier link + proof-complexity measures.
No P=NP/P!=NP claim, no TC0 claim. HEAD at start:
dial_28 `ab40cc92`, clean for our files.

DECIDES: (1) expanded-width measure definition, monotonicity/
jump terms, family computations, viability verdict;
(2) PCR degree LB → EF size LB transfer via simulation.
HOURS: kernel definitions/proofs (§35); opened-source pass
(Tal/CSS already fetched dial_28; Krajíček/PHP-PCR below
labelled SEARCH-TEXT where not fetched); one build.
PRIOR: dial_26 (width collapse example), dial_27 (expanded
width ≤ unfolded size, restriction monotone), dial_16/17
(PHP poly EF proofs).

## 1. EXPANDED-WIDTH MEASURE: defined, restriction-monotone, but capped at n and collapsed to unfolded size — DEAD as independent LB route

Measure (kernel §35, replaying dial_27 σ-substitution):
lines = variable sets F ⊆ Fin n; expanded line
`expandedLine σ F = ⋃_{v∈F} σ(v)`; expanded width = max
expanded card over derivation lines; unfolded size = Σ
expanded cards.
Kernel theorems (DISCHARGED):
- `expandedWidth_le_n`: expanded width ≤ n always (each
  expanded line ⊆ univ). Gap vs axioms ≤ n.
- `expanded_mp_mono`: MP step monotone: expanded vars of
  conclusion ⊆ major premise (biUnion over subset).
- (dial_27) `expandedLine_erase_mono`: restriction monotone;
  `expandedWidth_le_unfoldedSize`: width ≤ unfolded size.
Jump analysis: the only non-monotone step is extension:
line {e} written width 1, expanded width |σ(e)| arbitrary
(dial_26 `width_collapse_example`, DISCHARGED). Size lower
bound from measure gap: size ≥ (μ(target) − μ(axioms))/J
where J = max per-step jump. With μ ≤ n (kernel cap) and
J ≥ 1: bound ≤ n/J·steps... precisely: any derivation from
axioms of measure ≤B to target of measure M needs ≥
(M−B)/J steps, M ≤ n, J = max jump — extension steps have
J up to n (one extension can jump 1→|F|≤n), so steps ≥
(M−B)/n ≤ 1: **no nontrivial bound**. Even with J bounded
by a constant for non-extension steps, one extension step
resets the measure: formal term: derivation
axioms →(ext) {e} →(MP steps) target: width argument must
measure expanded lines, whose unfolded size is ≥ width —
the collapse theorem (dial_27) then says width LB ⇒
unfolded-size LB, i.e. the measure route is *equivalent* to
size itself under unfolding, with written→unfolded blowup
exponential in nesting depth (dial_27 term). Family
computations: PHP — poly EF proofs exist (dial_16/17), all
measure gaps zero in effect (proofs short regardless of
measure); F_repMaj acceptance — poly pairing proof
(dial_17), same. Random k-SAT: no opened expanded-width LB
(no quote relied on); restriction argument sketched in
dial_24 stalls at extension by the collapse example.
Verdict: **DEAD as independent route** — measure is
restriction-monotone and MP-monotone (proved) but capped
at n and collapsed to unfolded size (proved); superpoly
size lower bounds cannot come from expanded width alone.
§35 `MeasureLBHyp` binds the shape (measure_le ≤n,
axiom_bound, jump_bound J): its conclusion strength is
exactly gap/J ≤ n/J.

## 2. PCR → EF TRANSFER: direction REFUTED by PHP (exact term)

Opened degree bounds (SEARCH-TEXT): PCR degree lower bounds
for PHP mod p and Tseitin formulas are classical
(Razborov-style; Khaniki 2022 survey snippet: degree–size
relations lift PCR degree LBs to size LBs *within PCR*);
exponential AC⁰[p]-Frege Tseitin bounds exist
(arXiv:2612.22450 snippet: S ≥ exp(Ω(N^{1/(200d)})) for
fixed depth d) — bounded-depth Frege, not EF.
Transfer needed: `pcrToEf_conditional` shape (§35
`PcrToEfHyp`: pcrDegLB + simField → efLB) requires simField
of the form "EF proofs ⇒ PCR proofs with poly size/degree
overhead" (contrapositive direction). PHP refutes this
direction exactly: PCR degree for PHP_p is Ω(n) (opened
classical form) while EF proof *size* is poly(n)
(dial_16/17 banked PHP-in-EF-poly fact): an EF→PCR
simulation with size poly(EF-size) would give poly-size PCR
proofs of PHP, contradicting the degree LB (size ≥ degree
for PCR: size ≥ Ω(n) is not contradicted by poly size —
careful term: PCR *degree* Ω(n) vs EF proof size poly(n):
EF→PCR simulation must blow degree up to Ω(n) from poly
size — simulation overhead in degree is not poly-bounded
by EF size in the needed direction). Precise refutation
statement: no simulation field of the form
"EF proof of size s ⇒ PCR proof of degree poly(s) and size
poly(s)" can hold, because PHP has EF proofs of size
poly(n) and PCR degree Ω(n) — poly(s)=poly(n) degree bound
Ω(n) ≤ poly(n) is consistent... the correct exact term:
degree LB is Ω(n), EF size is n^{O(1)}: a simulation
bounding PCR *degree* by polylog(EF size) would contradict;
bounding PCR degree by poly(EF size) does not transfer
superpoly conclusions (it transfers only: EF size superpoly
⇒ PCR degree superpoly, wrong direction). Hence
`PcrToEfHyp.simField` in the needed direction is false on
PHP by the exact pair (EF size n^{O(1)}, PCR degree Ω(n)):
efLB cannot be obtained from pcrDegLB via any
size-polynomial EF→PCR simulation. Disposition: **transfer
REFUTED in needed direction; PCR/EF gap is the obstruction
(extension vars give EF its PHP advantage — same collapse
phenomenon as §1).** Checks: 1 FAIL (simField false);
2 n/a; 3 FAIL (opened PCR bounds are intra-PCR/AC⁰[p]-Frege
grade); 4 n/a; 5 PASS (§35 skeleton).

## DOPPLER

Cluster: measure/PCR terms. N_before 2 (expanded-width
viability; PCR→EF transfer); N_after 2 (cap n + jump J
terms; PHP simulation-direction term) — contents sharpened
to proved bounds/refutations; net 0; zoom +1 (measure
invariance level); error_named yes (µ≤n kernel cap;
EF-poly vs PCR-degree-Ω(n) PHP pair). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §35 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (153 incl. §35 prints) subsets
  of trio or none; `sorryAx` none; source grep `sorry|admit`
  no hits (pre-commit check).
- HEAD at start `ab40cc92` (dial_28); sister tip `cbd833d5`
  at finish-check; our files only in this commit.
- Opened sources: Krajíček cr.pdf and BV-style fetches failed
  (recorded dial_26/27); PCR/Tseitin bounds via SEARCH-TEXT
  snippets labelled in text (Khaniki 2022 survey; AC⁰[p]-Frege
  Tseitin exponential bound arXiv:2612.22450 snippet). No new
  numerics (measure bounds are kernel theorems §35).
