# WATSON — THE UNBUNDLED GAPS AND THE CAVEATS: every remaining unknown, searched abroad

*WATSON run Dec 9, 2026 (fourth pass). The program: unbundle the three gaps into question sets, search each; then WATSON the six caveats. The discipline unchanged: figures primary, world secondary, triangulate, decide.*

---

## GAP 1 — THE CONSTRUCTOR, unbundled into four questions

**(1a) How do you design a variant grammar deliberately (not by search)?**
Field: **program synthesis and grammar inference** (decades: from GP to modern LLM-guided synthesis); **genetic programming** — the perturbation knobs of Q73's operator are mutation operators, and GP's 40-year literature is the design of mutation for grammars specifically. Import: the knobs' design space, the mutation schedules, and the crossover operator for composing variants — all banked machinery.

**(1b) How do you evaluate a variant before building?**
Field: **design-space exploration and model checking** — the operator IS a model checker in structure: states, transitions, a property to verify (byte-identical reproduction, then the loss rate). Model checking's 40 years (SPIN, SMV, and the property-specification discipline) supply the operator's protocol: state encoding, transition relation, property language, counterexample generation. Import: the counterexample form — a model checker's failing trace is exactly a "this move sequence under-consumes" witness, which is Q73(c)'s leak-prediction in the field's own mature form.

**(1c) Is the dial causal or just a marker?**
Field: **causal inference — Pearl's do-calculus** (Pearl 1995; "its identifiability can be decided systematically using an algebraic procedure"; see also the causal-inference literature: "experimental correlation between two observations by no means implies the existence of a causal relation"). Import: the singleton-fraction correlation is *see*-conditioning; the dial's causal status requires *do*-conditioning — an intervention. **And the intervention exists in the program: Pose B's constructor IS the do-operator** — construct a carrier with an elevated singleton fraction and observe the survival change. The do-calculus supplies the design: which variables to intervene on, how to detect the confounder (the tier variable), and what distinguishes a dial from a marker. The check's "holds" verdict must be labeled observational; the constructor's build is the experiment.

**(1d) The constructor's search: how do you satisfy two conditions at once?**
Field: **matching theory** (Hall's theorem, 1935; the algorithms literature: augmenting paths, Hopcroft-Karp 1973). The bridge-set's two conditions (capacity ≥ 2 AND unbridged) are matching constraints on the residue — the constructor's search is a matching-feasibility problem, and the field's answer is augmenting-path search: start from any carrier, find the augmenting move that raises the unbridged count, iterate. Import: the augmenting-path algorithm as the constructor's search discipline — each iteration provably improves or certifies infeasibility.

---

## GAP 2 — THE UNBOUNDEDNESS VERDICT, unbundled into three questions

**(2a) What is the demand's growth law really?**
Field: **the scaling-laws literature** — the exponent races. The demand's law is classified accelerating-under-projection; the attribution question (Q68) is the field's instrument-vs-instance question. Import: the scaling-exponent discipline (the polarization field already built it for Arıkan's kernel: the exponent μ ≈ 3.627, then the near-optimal 2) — the demand's exponent should be *estimated with the same machinery*, and Q68's attribution decides whether the exponent is the grammar's or the ruler's.

**(2b) Does the capacity curve outrun the demand — how is that race formally compared?**
Field: **the parallelism scaling race** — Amdahl (1967) vs Gustafson (1988) vs Gunther's Universal Scalability Law (cited in the corpus's own Society of Agents article). Amdahl's law IS a capacity-vs-demand race: the serial fraction caps speedup exactly as the bridges cap the yield; Gustafson's counter-move (scale the problem with the resources) is the demand-side re-anchoring; the USL adds the coherence cost term — **which is Run 938's consumption ratio, already measured (0.933 → 0.958)**. Import: the race has a formal literature with a named law family; the corridor-transform's capacity curve should be fit against the USL form — coherence κ is the bridge rule's knob, and the USL predicts the peak-and-decline that Pose C's persistence condition must survive.

**(2c) What does "unboundedly" mean formally?**
Field: **asymptotic domination** — the big-O/o hierarchy is the formal language of "faster forever": capacity_T(n) = Ω(demand(n)) is the C1 criterion in the field's own notation, and the persistence condition (C2) is the "for all sufficiently large n" clause, which the field handles with standard eventually-dominates arguments. Import: the criterion as posed is already in the field's formal language — Pose C banked it correctly; the remaining work is the growth-law measurement (2a) that determines the dominance direction.

---

## GAP 3 — THE FORMALIZATION, unbundled into three questions

**(3a) The seam formalization: how do you port a proven case-analysis into Lean cheaply?**
Field: **interactive theorem proving** — mathlib's 1.5+ million lines, and the porting literature (Isabelle/HOL ↔ Lean migrations are documented practice). The seam's content is named exactly (the coverage case analysis, the propagation lemmas, the 693 shifts); the field's answer: port by lemma-lattice — map the case structure onto mathlib's existing order/decide infrastructure first, and let the automation absorb the 693 shifts before hand-proving anything. Import: the porting discipline and the automation-first order of operations.

**(3b) The print routing: which proof system carries which leaf?**
Field: **reverse mathematics** — "a program in mathematical logic that seeks to determine which axioms are required to prove theorems of mathematics"; the Big Five subsystems (RCA₀, WKL₀, ACA₀, ATR₀, Π¹₁-CA₀). Import: **this is the field the print chain's routing question lives in.** Run 894's collision (the leaf provable in EF and up, not S₁₂) is a reverse-mathematics-shaped result; the routing spec (Q49) should be written in the field's own terms — the leaf's subsystem located, the equivalences over the base system stated, the "which axioms are required" question answered by the program's own methods. The routing row stops being a bespoke analysis and becomes an instance of a 50-year-old program.

**(3c) The leaf's formal status: what does carrying a statement across proof systems require?**
Field: **proof-carrying code and certificate-checking** (decades: from Necula's PCC to modern certificate translation). Import: the leaf travels with a *certificate* whose check is the S₁₂-legal part; the certificate-carrying discipline defines exactly what the checker may consume and what the producer must pre-verify — the print chain's architecture question, answered by a field that certifies computations the verifier cannot itself perform.

---

## THE SIX CAVEATS, each WATSON'd

**C1 — Q73 is a convergence loop of unknown length (and the bridges may need process-modeling).**
Field: **model checking and EM-style convergence** — the fields' answer: exact-reproduction targets on deterministic systems terminate finitely when the state is sufficient (the grammar is deterministic; the banked world is finite at every width — the reproduction is a finite check per width, and the loop is over widths, not over hypotheses). The process-modeling risk has a named remedy in the field: **declare the completion a transition system** — states plus the bridging relation — which is the model-checker's standard move and is strictly more expressive than the state map. The risk is priced: the operator's redesign, if needed, lands in a known form.

**C2 — correlation ≠ controllability.**
Field: **do-calculus** (grounded above). The intervention is the constructor's build; the confounder is named (the tier variable); the do-calculus's own procedure decides identifiability before the experiment is run. The caveat's resolution is Pose B itself — and the field says the *order* matters: identifiability first (is the singleton fraction a do-able variable in the grammar?), experiment second. Import: the identifiability check is a document pass over the grammar's rules — cheaper than the build.

**C3 — Pose C's capacity function is single-curve; the Slepian-Wolf/CSS imports produce rate regions.**
Field: **capacity regions** — information theory has been scoring region-valued criteria for decades (the network-coding multicast region is a cut-condition REGION; the Slepian-Wolf region is literally the field's founding object). Import: generalize the criterion from a curve to a region — the corridor-transform condition becomes "the demand point lies inside the transform's achievable region, eventually." The region formalism is native to two of the four imported fields; the criterion generalization inherits their theorems.

**C4 — the verification edge (~n = 27–30) caps what a constructor can demonstrate.**
Field: **industrial SAT solving** — the killing evidence's brute family ("brute None over 600,370 cubes") is literally a UNSAT instance: encode the certifier-cube search as SAT and hand it to a modern solver (the SAT competition's scaling: industrial instances with billions of clauses are routine). Import: the killing evidence at n = 30–40 becomes solver scale, not brute scale — the verification edge moves from 27 to the SAT solver's horizon, which is the constructor's horizon. **This is the unqueued sub-project's answer: the verification scales by representation change (brute → SAT), the same move Run 926 just proved for the τ-form (decide → theorem).** Second field: **risk-limiting audits** (grounded: "risk-limiting audits eliminate the need to count all the ballots to obtain a rapid test"; "sublinear risk-limiting audits") — for the demonstration tier (not the kernel tier): a statistical certificate at scale, with the audit mathematics deciding the sample sizes. The record's discipline boundary applies: RLA-style statistical certificates bank in the demonstration column, never the kernel column.

**C5 — success increases the serial lean load; the cascade's wall-clock is unmeasured.**
Field: **distributed build systems** (ccache, distcc, Bazel's remote caching — decades of engineering). The certification builds share dependency oleans; a build cache eliminates re-verification of unchanged modules, and the serialization exists only because of the OOM co-residency — which Run 926's theorem route dissolves at the source. Import: build-cache practice + the theorem route = the queue parallelizes where the modules are provable. The engineering is off-the-shelf.

**C6 — the band census's scaled-width sweep (n = 20–24) unconfirmed.**
Field: the sweep's feasibility is computable from banked numbers: the compressed absence-check at ~136 f-calls per cell (Run 896's measured law) over ~9.2M accepted carriers at n = 24 ≈ 1.25 billion f-calls — hours on the free lanes, EXACTLY, no sampling needed. **The record's discipline (witnesses, not filters) means the sweep runs exactly when it runs at all** — the risk-limiting-audit mathematics is the fallback only if the exact sweep is priced out of reach, which it is not. Import: the field confirms the sweep's feasibility; the census's own instruments execute it.

---

## THE TRIANGULATED VERDICT

Every unbundled question and every caveat maps to a field with years-to-decades of backing: program synthesis, model checking, do-calculus, matching theory, the scaling-exponent literature, Amdahl/Gustafson/USL, asymptotic domination, mathlib porting, reverse mathematics, proof-carrying code, EM/model-checking convergence, capacity regions, industrial SAT solving, risk-limiting audits, distributed build systems. **The record's remaining unknowns are all studied shapes.** The endgame — including its risks — is a bibliography.

Sources (read this session via search results and the earlier fetched corpus articles):
- [Pearl, "Causal diagrams for empirical research" (1995, the do-calculus)](https://proceedings.mlr.press/r0/pearl95a/pearl95a.pdf)
- [Do-Calculus and Causal Interventions: A Practical Guide](https://medium.com/data-science-collective/do-calculus-and-causal-interventions-a-practical-guide-to-asking-what-if-questions-f6783bbfb28d)
- [Reverse mathematics (Wikipedia; the program and the Big Five)](https://en.wikipedia.org/wiki/Reverse_mathematics)
- [Reverse mathematics and philosophy (arXiv 2026)](https://arxiv.org/html/2609.25183)
- [Risk-limiting audit (Wikipedia)](https://en.wikipedia.org/wiki/Risk-limiting_audit)
- [Risk-Limiting Audits (NCSL)](https://ncsl.org/elections-and-campaigns/risk-limiting-audits)
- [Sublinear Risk-Limiting Audits from Direct Ballot Selection (arXiv 2026)](https://arxiv.org/html/2605.18670)
- [Amdahl (1967), Gustafson (1988), Gunther's USL — cited in the corpus's own Society of Agents article, fetched this session](https://adventuresinml.substack.com/p/how-a-society-of-agents-would-work)
- [Edmonds, Transversals and matroid partition (NIST J. Res. 1970)](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf)
- [Hall's marriage theorem (Wikipedia)](https://en.wikipedia.org/wiki/Hall%27s_marriage_theorem)
- Plus the four-field grounding of the first WATSON pass (polarization, network coding, superconcentrators, matroids), banked in watson_mint_import.md.
