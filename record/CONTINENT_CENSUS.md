# Continent census — all continents found within a declared boundary

**Boundary (declared before the search):** every arXiv category appearing in five broad
sweeps (`all:"P vs NP"`, `all:"P versus NP"`, `all:"circuit lower bounds"`,
`all:"proof complexity" AND all:"NP"`, `all:"average-case complexity" AND all:"NP"`,
200 results each, 315 entries total), plus the closures already held in
`TETHER_VPVNP_TRANSFER_RECORD.md`. Anything outside this boundary is terra incognita by
definition and is **not** a found continent.

**Reproduce with:** `continent_census.py`.

**Rule applied to every country:** one of the held rules — algebrization (AW09),
relativization (BGS75), natural proofs (RR94), GCT occurrence obstructions, coAM
nonadaptive barrier (TR26-052), Pich–Santhanam premise-drop barrier, Average-Case AH
(proved), Lipton–Young set existence, half-Levin (GJK), Levin domination. A country with
no applicable rule is marked TOOL or IN CONDITIONAL, never silently excluded.

## The continents and their countries

| # | continent (arXiv categories, hits) | countries (recursive L2) | rule applied | decision |
|---|---|---|---|---|
| 1 | COMPUTATIONAL COMPLEXITY `cs.CC` 257 | circuit lower bounds 404; conditional implications 285; fine-grained 259; average-case/sampling 219; proof complexity 166; arithmetic VP/VNP 149; constructive refuters 131; barriers 124; crypto 86; antichecker/meta 39 | coAM nonadaptive; Pich–Santhanam; Average-Case AH; Lipton–Young | **IN** — the live continent; four countries survive, six cut or conditional |
| 2 | LOGIC / PROOF THEORY `math.LO` 39, `cs.LO` 33, `cs.FL` 3 | bounded arithmetic (`PV_1`, `S^1_2`, `T^1_2`, `APC_1`, `V^0`, `V^0_2`); EF / Frege; iEF; resolution; IPS; resource-bounded unprovability | Pich–Santhanam: premise-drop barred; `S^VP` **undefined** — require definition, no boundary | **IN CONDITIONAL** — premises unproved |
| 3 | ALGORITHMS `cs.DS` 30 | fine-grained; SETH/ETH; 3SUM; derandomization | relativization; fine-grained assumption-dependence | **OUT** as a direct route — TOOL only |
| 4 | QUANTUM `quant-ph` 26 | quantum oracle separations; BQP; QMA; quantum PCP | relativization; no classical crossing | **OUT** for Boolean transfer |
| 5 | COMBINATORICS / DISCRETE `cs.DM` 17, `math.CO` 17 | random restrictions; switching lemmas; monotone circuits; graph constructions | natural proofs constrains constructivity | **TOOL** — feeds circuit lower bounds |
| 6 | ALGEBRAIC GEOMETRY / REPRESENTATION `math.AG` 10, `math.RT` 7 | GCT; occurrence obstructions; moment polytopes; variety membership; algebraic natural proofs | GCT occurrence excluded; algebrization; μ(f) has no circuit bridge | **OUT** for transfer — algebraic ground certified |
| 7 | MACHINE LEARNING / AI `cs.LG` 10, `cs.AI` 10 | boosting reductions; learning from failures; computational-gap learning | coAM bars nonadaptive; adaptive is the survivor, unproved | **IN CONDITIONAL** — supplies the adaptive mechanism |
| 8 | PROBABILITY / STATISTICS `math.PR` 7, `math.ST` 2 | probabilistic method; concentration; random sampling; union bound | natural proofs; Average-Case AH is proved by sampling | **TOOL** — no standalone route |
| 9 | INFORMATION / CRYPTOGRAPHY `cs.IT` 6, `cs.CR` 5 | OWF; witness encryption; obfuscation; communication complexity of missing-string | OWF premise; half-Levin withholds witness | **IN CONDITIONAL** |
| 10 | PHYSICS / STATISTICAL MECHANICS `cond-mat.stat-mech` 5, `math-ph` 3, `hep-th` 2, `physics.*` 4 | observer theory; topological / homology claims; thermodynamic analogies | rejected claimant family — no opened receipt | **OUT** |
| 11 | NUMBER THEORY / GROUP THEORY `math.NT` 3, `math.GR` 5 | algebraic constructions | algebrization | **TOOL** only |
| 12 | PERIPHERAL `cs.CL` 3, `math.NA` 3, `cs.OH` 2, `math.HO` 2, `econ.EM` 2, `cs.DC` 2 | NLP; numerical analysis; history; economics; distributed systems | no bearing on Boolean separation | **OUT** |

## Gate status

- **All 12 continents inside the boundary are found and ruled IN / OUT / TOOL / CONDITIONAL.**
- **All countries of each continent are recursively listed above**; the ten class counts for
  continent 1 come from `THEOREM_CLASS_CENSUS.md` (831 records, one closure).
- **No descent was permitted before this census.** The earlier map had descended on partial
  cuts; this census is the re-verification demanded by the gate rule.
- **Terra incognita remains outside the boundary.** A closure that appears in no sweep and is
  held in no record cannot be named — Fig 13 :134-136. This is a status, not a verdict.

## Permission to descend

Granted for the countries of continents 1, 2, 7 and 9 (the IN / IN CONDITIONAL ones).
Within continent 1, the two amber gates — four open premises and ℓ-gap realization —
remain uncut; they are the next legitimate descent, not an exclusion.

## What this does not measure

- Category co-occurrence is a measurement of *where text appears*, not what a theorem settles.
- The sweep is one corpus (arXiv); Zenodo was size-capped, OpenAlex/Semantic Scholar budgeted.
- A continent marked OUT is ruled out **for the Boolean transfer**, not for all mathematics.
- Fig 8 :39 — finding no other continent in this boundary is not a proof that none exists.

---

# ADDENDUM — THE BOUNDARY WAS TOO SMALL (2026-11-27)

Asked "are there only 12 continents, are you certain?" — **No.** The 12 were relative to
the first declared boundary. A second, wider sweep (`continent_census_wide.py`: 14 queries
across optimization, biology, economics, control, philosophy, chemistry, network science,
statistics; 529 entries, 528 unique titles) found new arXiv categories and therefore new
continents:

| # | new continent | categories (hits) | countries | rule | decision |
|---|---|---|---|---|---|
| 13 | OPTIMIZATION / MATH. PROGRAMMING | `math.OC` 73 | NP-hard optimization, convex relaxation, SDP / SoS hierarchies | natural proofs; SoS/IPS belongs to continent 2 | TOOL / IN CONDITIONAL via SOS/IPS |
| 14 | NETWORK / SOCIAL SCIENCE | `physics.soc-ph` 59, `cs.SI` 50 | network science, graph limits, property testing | no Boolean crossing | OUT / TOOL |
| 15 | SYSTEMS / CONTROL | `eess.SY` 36 | control theory, robust optimization | no Boolean crossing | OUT |
| 16 | DYNAMICAL SYSTEMS / TOPOLOGY | `math.DS` 12, `math.DG` 13, `math.GT` 6, `math.AT` 6 | solution-space topology, Betti numbers, homotopy | rejected homology/Betti claimant family | OUT for that claim; TOOL otherwise |
| 17 | COMPUTATIONAL GEOMETRY | `cs.CG` 11 | geometric algorithms, VC dimension | no direct separation | OUT / TOOL |
| 18 | GAME THEORY / ECONOMICS | `cs.GT` 8, `econ.GN` 11 | complexity of equilibria, PPAD | PPAD distinct from NP | OUT |
| 19 | QUANTUM BIOLOGY / CHEMISTRY | `q-bio.QM` 7, chemistry queries | molecular complexity, chemical reaction networks | no Boolean crossing | OUT |
| 20 | STATISTICAL ML / NEURAL | `stat.ML` 37, `cs.NE` 11 | statistical learning, neural networks, boosting | coAM bars nonadaptive; adaptive unproved | IN CONDITIONAL (extends continent 7) |

Peripheral extensions (`eess.SP`, `cs.MA`, `cs.CY`, `cs.CL`, `stat.ME`, `stat.CO`, `stat.AP`)
extend continents 8, 10 and 12 without creating new ones.

**Revised census:** 20 continents within the *widened* boundary; still four IN / IN
CONDITIONAL core continents (1, 2, 7, 9), with continent 20 adding a conditional extension.

**Certainty statement:** this is still NOT certainty. arXiv has categories neither sweep
touched, and non-arXiv literature (Zenodo theses, books, patents, unpublished frames) was
never censused. The honest form of the claim is: *all continents found within the declared
and widened boundary, recursively enumerated and ruled; terra incognita remains outside by
definition.* Fig 8 :39 — a search that finds no further continent in a boundary is not a
proof that none exists.

---

# FINAL ADDENDUM — FULL ARCHIVE SWEEP TO SATURATION (2026-11-27)

`continent_census_full.py` swept all 20 arXiv archives with broad terms (141 categories),
but broad terms like "lower bound" produced false positives in particle physics.
`continent_census_saturate.py` therefore swept all 20 archives with **complexity-specific**
terms (NP-complete, polynomial-time, Turing machine, computational complexity, P = NP,
complexity class, Boolean satisfiability), repeating until saturation:

- pass 1: 143 categories across all 20 archives, zero failed archives;
- pass 2: 143 categories, **0 new** → SATURATED;
- category tally: `arxiv_category_tally.json`; saturation log: `continent_saturation.json`.

Every one of the 143 categories maps to a continent. The previous 20 continents cover
complexity, logic, algorithms, quantum, combinatorics, algebraic geometry, learning,
probability, crypto, physics, number theory, optimization, networks, control, topology,
computational geometry, game theory, chemistry, statistical ML and peripherals. Six
continents are newly required by categories the saturated sweep surfaced:

| # | new continent | categories | rule | decision |
|---|---|---|---|---|
| 21 | ASTROPHYSICS | `astro-ph.CO/EP/GA/HE/IM/SR` | no Boolean crossing | OUT |
| 22 | COMPUTER SYSTEMS & APPLICATIONS | `cs.AR/CE/CV/DB/DL/GL/HC/IR/MM/MS/NI/PF/PL/RO/SC/SD/SE` | implementation layers, no separation | OUT / TOOL |
| 23 | PURE ALGEBRA & ANALYSIS | `math.AC/CA/CV/FA/GM/OA/QA/RA/SG/SP` | algebrization; no circuit bridge | OUT / TOOL |
| 24 | CATEGORY THEORY | `math.CT` | no opened crossing | OUT |
| 25 | METRIC GEOMETRY | `math.MG` | no opened crossing | TOOL |
| 26 | NONLINEAR DYNAMICS | `nlin.AO/CD/CG/PS/SI` | observer / Hamiltonian claimants rejected | OUT |

Remaining categories are extensions of existing continents: `econ.TH` -> 18,
`eess.AS/IV` -> 15, `gr-qc / hep-* / nucl-* / math-ph / physics.*` -> 10/16,
`q-bio.*` full set -> 19, `q-fin.*` -> 18, `stat.*` -> 8, `cond-mat.*` -> 10.

**Census status: 26 continents, all 143 arXiv categories assigned, saturated within the
arXiv boundary.** This is the strongest honest form of "all continents found" available
here: a complete pass over every arXiv archive, repeated until it added nothing.
Non-arXiv literature (Zenodo theses, books, patents, unpublished frames) remains outside
this boundary and uncensused; Zenodo was size-capped, OpenAlex budgeted, Semantic Scholar
rate-limited in this environment. Fig 8 :39 still governs that exterior.

---

# ZENODO CROSS-VALIDATION (2026-11-27)

`zenodo_crosscheck.py`: 15 complexity queries × 4 pages × 25 records from Zenodo's API
(the size cap was found to be 25, with working pagination — the earlier "Zenodo capped"
note was a URL/parameter error, now corrected). **1,261 unique records.**

Zenodo has no controlled categories — only keywords and description text — so records were
classified by text against the 26 continents:

- **870 matched** at least one continent; **all 26 continents appear** in the matches
  (continent 1: 649; 2: 390; 3: 413; 23: 214; down to 24: 1 and 25: 2).
- **175 noise**: biodiversity / taxonomy / heritage records from Zenodo's full-text index
  (its "P vs NP" total is ~1.45 million, so broad queries pull unrelated deposits).
- **216 unmatched**: overwhelmingly `testFolder1/2` placeholders and metadata stubs
  ("This is the title for testFolder1"), plus unrelated medical / blockchain / health
  deposits. No coherent complexity domain among them.

**Verdict: no new continent on Zenodo.** The 26-continent census is corroborated by a
second corpus whose closure differs (Fig 2 :31 — two independent closures, not one pool
counted twice). Still outside: books, patents and unpublished frames. The honest claim is
now "saturated within arXiv, cross-validated on Zenodo", not "all continents absolutely".
