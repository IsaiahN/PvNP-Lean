# ROOM anabelian_115 — SEMANTIC AUDIT OF "ANABELIAN GEOMETRY" AGAINST `OrderPredicate110`, `hAbs`, `hPP` (records-only WATSON room)

MODE: grounded. Records-only WATSON room `anabelian_115` in `C:\Users\Admin\Desktop\decode\PvNP-Lean`. User direction (verbatim): "so you dont think that 'Anabelian geometry' can help us", following the earlier correction "check semantically too not just words". Fixed budget [A]: **<= 600 s wall, 0 Lean builds, 0 git commands, 0 edits to existing files, no `REMAINING_TASKS.md` touch**, additive tolerance `E = 0` fixed before search, refusal `refusal_scope_115` booked, no re-widening. Disjoint deliverables ONLY: `papers/anabelian_115.json` + `papers/anabelian_115.md`. Closure declared as a formal condition per room ([D]): `ClosureGamma115 := FrontierThreshold110.ClosureGamma110 := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49`, witnessed by `closureGamma110` (`lean/FrontierThreshold110.lean:55`) with no added constant; outside it the universe is unclosed, a compound of ∞, and nothing about it is asserted. No unconditional P=NP or P≠NP claim.

```
DECIDES:     whether "Anabelian geometry" — verified 0 rows in the 1,303-field
             priority ledger, 2,606-bond library, and all three overlay coverage
             files, yet a top-level folder in constantterm/gln with
             Results.section_conjecture_theorem := sorry — contributes
             semantically to our exact bottleneck. Answer: NO crossing. Its
             injectivity/reconstructibility shape (curve determined by profinite
             π₁ + Galois action; rational points as sections of
             1 → π₁(X_geom) → π₁(X) → Gal(k̄/k) → 1) lands only on the
             equality/injectivity half we already have (CanonicalFingerprint103,
             EQMemP48), with NOVELTY = 0. It supplies neither the degree-k
             decider D(C,q) ↔ q ≤ #SAT(C) (OrderPredicate110 /
             PPSubsetPCeqP48 ≡ thresholdComparisonEQ49) nor an hAbs or hPP
             import path. CROSSES = 0.
HOURS:       0 Lean builds, 0 kernel receipts, 0 new .lean declarations;
             records-only ledger + Wikipedia + gln primary-source audit within
             the fixed <=600 s wall ([A]); refusal_scope_115 booked without
             re-widening.
PRIOR CASE:  papers/threshold_110.md (:70 OrderPredicate110, :428
             eqMemP48_and_orderPredicate110_iff_pPEqP43, :486
             eqOnly_adversary_no_halving, :164 orderPredicate110_iff_pPEqP43);
             papers/unlimited_108.md (FingerprintBridge108,
             CanonicalFingerprint103); papers/conjunction_112.md
             (hAbs ∧ hPP ↔ ¬ PEqNP40); papers/composition_113.md
             (3 network↔circuit compositions, all exact failing terms);
             papers/bridge_import_111.md (WATSON eight steps);
             papers/self_insert_generative_overlay_92.md (GENERATIVE MINIMUM);
             papers/face_census_103.json /shadow_worlds; Theorem 58.2 N = 2^n.
ANALOGUE:    A scale that can certify two objects are the same weight (a
             fingerprint / reconstructibility theorem) is not a scale that
             reports which pan is heavier at 2^(n-1)±1. Grothendieck's section
             bijection trades rational points for conjugacy classes of
             splittings — existence and equality of sections, never an order on
             the 2^n-assignment count fiber of an arbitrary 3-CNF.
LIMIT:       closure(Gamma115)-relative semantic finding only ([D]); no oracle
             separation refutes the unrelativized statements; no claim that
             anabelian geometry cannot help outside closure(Gamma115). gln's
             Results.section_conjecture_theorem ends in := sorry — a conjecture
             statement, not a receipt. Four forbidden currencies banned ([A]);
             Monty-Hall fractional coverage is search only ([B]); UNBUNDLE and
             IMPORT remain independent ([C]). CROSSES = 0.
```

## Verbatim between-room questions

> [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
> [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
> [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
> [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

**Application in this room.** [A] `<= 600 s`, `0` Lean builds, additive `0`, fixed degree `k`, `Set.univ`, four forbidden currencies refused up front; `refusal_scope_115` booked, no tolerance re-widening. [B] Fractional coverage of candidate mechanisms is search/filter only (Fig 9 :60), never a proof obligation. [C] Two independent moves: UNBUNDLE separates (i) equality-only reconstruction vs missing order/comparison from (ii) conjecture statement vs kernel receipt; IMPORT separately evaluates five opened real counterparts and imports 0 atoms. [D] `ClosureGamma115` is a formal condition; the unclosed universe is a compound of ∞ and unasserted.

## 0. Verified coverage gap and exact bottleneck

| corpus | rows | "Anabelian geometry" hits (case-insensitive `anabelian`) |
|---|---:|---:|
| `papers/constraint_sorted_field_priority_94.json` | 1,303 fields | **0** |
| `papers/generative_bond_library_93.json` | 2,606 bonds | **0** |
| `papers/watson_overlayA_coverage.json` | — | **0** |
| `papers/watson_overlayB_coverage.json` | — | **0** |
| `papers/watson_overlayC_coverage.json` | — | **0** |
| `papers/research_field_taxonomy_89.md` | 1,303 fields | **0** (nearest: `Algebraic geometry` :261 MODEL / `space+spectrum` / AF-01; `Number theory` :277 MODEL / `time+spectrum` / AF-19). A dated taxonomy addendum is owed, never a silent edit. |

The field was therefore never given a generative dossier, 9-slot self-insert binding, deeper-subcase expansion, or D1–D5 grading. Yet it is a top-level folder in `https://github.com/constantterm/gln/tree/main/AnabelianGeometry` (15 subfolders including `SectionConjecture`, `CoveringTowers`, `TameKummerData`, `ProPReciprocityLaw`, `ReciprocityLaw`, `AbsoluteGrothendieckConjecture`) and appears in `Results.section_conjecture_theorem` of `Challenge.lean` via `MainClauses.AnabelianReciprocity.*`, **which ends in `:= sorry`**.

**Exact bottleneck (`lean/FrontierThreshold110.lean:70-73`):**
```lean
OrderPredicate110 := ∃ k : ℕ, ∃ D : CNF ℕ × ℕ → Bool,
  ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
  ∀ C q, D (C,q) = true ↔ q ≤ SharpSAT C
```
`orderPredicate110_iff_pPEqP43` (:164) and `eqMemP48_and_orderPredicate110_iff_pPEqP43` (:428) make this the single unpaid order step: `PPSubsetPCeqP48 ≡ thresholdComparisonEQ49`. What we already have is the equality/injectivity half — `CanonicalFingerprint103` (`FrontierNewAtom103.lean:95`), `EQMemP48`, `FingerprintBridge108` (`FrontierUnlimited108.lean:140`), whose exact ceiling is `fingerprintBridge108_sandwich_110` (:386). `eqOnly_adversary_no_halving` (:486) proves equality-only queries cannot halve a count interval. Theorem 58.2 imposes the `N = 2^n` full-read floor (`≥ N` actions, `≥ N(1+⌈log₂ N⌉)` bits).

## 1. WATSON eight steps (canonical order, `papers/bridge_import_111.md` §2)

**Step 1 — State the question in effect terms.** Does the anabelian effect shape — reconstruction of an arithmetic object from its profinite fundamental group with Galois action, and rational points as sections of `1 → π₁(X_geom) → π₁(X) → Gal(k̄/k) → 1` — supply (a) anything new for the equality/injectivity half (`CanonicalFingerprint103`, `EQMemP48`), or (b) the missing degree-`k` deterministic decider `D(C,q) ↔ q ≤ #SAT(C)` at granularity 1, additive 0, `Set.univ`, no richer oracle, no super-polynomial size, no approximation/randomness, no model change, hence an advance on `OrderPredicate110`, `hAbs : ValiantReceiptAbsence36`, or `hPP : PEqNP40 → PPEqP43`? Function: `MODEL`/`COMPUTE`; Fig-13 cell: `space+network` (profinite incidence on arithmetic space) and `time+spectrum` for the number-field side; AF-19 FORMAL-GROUNDING / AF-01 NETWORK-ROUTING are nearest families, but no family supplies the typed order bond.

**Step 2 — Domain census before any figure line.**

| domain | actors | currency (separate, never summed) | anchor |
|---|---|---|---|
| Tether closure | `OrderPredicate110`, `EQMemP48`, `CanonicalFingerprint103`, `FingerprintBridge108`, `C1..C48` | `[bits]`, `[actions]`, `[count]`, `[precision]`, `[sign_collisions]` | `FrontierThreshold110.lean` receipts, Theorem 58.2 `N=2^n` |
| Anabelian geometry (Wikipedia / gln) | `π₁(X)`, `π₁(X_geom)`, `Gal(k̄/k)`, `X(k)`, sections/conj, tame/pro-p covers, cusp inertia | `[isomorphism class]`, `[section existence]`, `[cover index]` — no `#SAT` count currency | Mochizuki 1996 injectivity; Pop 1994; Neukirch–Uchida 1969; section conjecture statement |
| Four shadow worlds | folklore, PSPACE, Beigel 1994, Green/Rothe | no new currency | `face_census_103.json` /shadow_worlds |

R arity 5, asymmetric (`hAbs` lower-bound vs `hPP` upper-bond, C25), uniform over arbitrary 3-CNF on `n` variables with `N = 2^n`; union rather than partition ([C]); dependency order: verified gap → 9-slot generation → D1 unbundle → D2 finite ground → D3 shadow → D4 guard → D5 settlement → verdict.

**Step 3 — TETHER search (primary, verbatim).**
- Fig 5 :65 `"The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM."` → `MyBond115_Anabelian_geometry_01` and `_02` are bound as ordinary refusable terms before testing (generative minimum); neither is settled (Fig 5 :70 `"A term is settled when the ground pays for it."`).
- Fig 6 :21 `"MINT composes inside the closure and can never add an atom."` + :22 `"NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."` → composing equality-only anabelian data inside `closure(Γ115)` cannot add `OrderPredicate110`; `CROSSES = 0`.
- Fig 6 :30 `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."` → §5 effect-shape test: only injectivity travels; profinite/Galois causes do not.
- Fig 8 :32 `"Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom."` + :39 `"So a search that finds nothing is never a proof of absence."` → all refusals formal inside `closure(Γ115)` only ([D]).
- Fig 9 :5 `"are not one hard question but several well-formed ones. Split it rather than search."` + :54 `"And when the split lands on a union rather than a partition, unbundle before you search again."` + :60 `"Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."` → [C] splits equality/injectivity vs order and statement vs receipt; [B] fractional coverage is search only.
- Fig 12 :46 `"A bond is the typed relation between two operands."` + :125-126 (two currencies do not add) + room 66 `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66` → anabelian reconstructibility is related to our fingerprint half, but is not an exchangeable-currency bond to `[count]`.
- Fig 13 :134 `"So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence,"` → `INERTNESS-EqualityOnlyReconstruction115` and `OUT-OF-REACH` are verdicts, not silence.
- **Triangulated** (Fig 5 :65/:70, Fig 6 :21-22/:30, Fig 8 :32/:39, Fig 9 :5/:54/:60, Fig 12 :46/:125-126, Fig 13 :134). **Explicit figure silence:** no figure line governs whether an unrelativized polynomial-degree CNF→hyperbolic-curve encoding with `#X_C(k) = #SAT(C)` exists, or the concrete degree `k` of a future kernel witness; gap for the Ground Maintainer, not a licence to assert existence or impossibility. Strain test: no figure line strained by this question document.

**Step 4 — WORLD search (secondary, taxonomy-seeded, opened sources only).** Wikipedia "Anabelian geometry" (`oldid=1391076429`, last edited 12 Dec 2026), Wikipedia "Section conjecture" (`oldid=1394033397`, last edited 30 Dec 2026), `https://github.com/constantterm/gln` (README + `AnabelianGeometry` folder), raw `AnabelianGeometry/SectionConjecture/Statement/Main.lean`, raw `AnabelianGeometry/SectionConjecture/Statement/FundamentalGroups.lean`, raw `Challenge.lean` (`Results.section_conjecture_theorem`), plus exact citation records for Neukirch–Uchida 1969, Nakamura–Tamagawa 2001, Mochizuki 1996 / 2003 / 2012–2015, Pop 1994, Hoshi 2016, Collas–Murotani–Yamaguchi 2025. Every primary PDF not opened in this room is explicitly marked as citation-record-only (D5 honesty).

**Step 5 — Triangulate.** Low-overlap figure lines (Fig 5, 6, 8, 9, 12, 13) agree that the field is free, the typed bond is not, and the exchange is uninhabited in `closure(Γ115)`. The world corroborates: all five real solved counterparts achieve existence/isomorphism/reconstruction in restricted closures, none produces a count-order comparator. Wikipedia's section-conjecture verification report and gln's `sectionConjecture` theorem share one evidence pool (Fig 2 :40) and are counted once; disagreement with the `:= sorry` receipt grade is reported, never averaged.

**Step 6 — Decide (figures primary).** `OrderPredicate110` NOT SUPPLIED; `hAbs` NOT SUPPLIED; `hPP` NOT SUPPLIED; `CROSSES = 0`. Cost if wrong: mistaking an injectivity/fingerprint theorem or a `:= sorry` conjecture statement for an order receipt would book a false crossing. Undoable: yes, on one typed, priced, non-relativizing, kernel-settled inhabitant (`EXIT=0`, `[propext, Classical.choice, Quot.sound]`, `0 sorryAx`) with `EXIT=0` and an opened theorem body for any external import. Reversed by: such an inhabitant, or a published theorem body supplying a degree-`k` deterministic `D(C,q) ↔ q ≤ #SAT(C)` without forbidden currencies.

**Step 7 — Record.** All bindings, D1–D5 gradings, deeper subcases, real counterparts and exact failing terms are recorded in `papers/anabelian_115.json`; the 16-figure compliance table and five-failures audit follow below.

**Step 8 — MANUFACTURE (refused).** Both generated candidate bonds score `SUPPORT × REACHABILITY × NOVELTY = 0` and carry exact failing terms; no genuine new import path survives, so `MANUFACTURE = REFUSED` and the room negative-carves with exact terms (`REFUSAL-115-EQUALITY-ONLY-RECONSTRUCTION`, `REFUSAL-115-CONJECTURE-NOT-RECEIPT`, `REFUSAL-115-TAME-TOWER-COUNT-OUT-OF-REACH`). The two `MyBond115_*` ordinary refusable terms are the generative-minimum candidates (Fig 5 :65), not a manufactured import path or a receipt.

## 2. Generative minimum: two fully bound candidate bonds (9 slots each, `watson_mega_question_69.md` §5)

### 2.1 `MyBond115_Anabelian_geometry_01` — toward (A) `hAbs : ValiantReceiptAbsence36`

- **1. FIELD / SUBSTRATE:** Anabelian geometry; specific use case = Grothendieck section conjecture / rational points as sections of `1 → π₁(X_geom) → π₁(X) → Gal(k̄/k) → 1`, Wikipedia "Anabelian geometry" §*Formulation of a conjecture of Grothendieck on curves* + Wikipedia "Section conjecture", gln `AnabelianGeometry/SectionConjecture/Statement/FundamentalGroups.lean` (`IsPoint`, `All`, `SectionHasLocalPoints`) and `Main.lean`. `closure(Γ115)` [D]; hyperbolic closure `2−2g−n < 0`, `g ≥ 2`, `k` finitely generated over ℚ. Fixed tolerance `E = 0`, fixed degree `k`, `Set.univ`, B1–B8 refusals never widened [A].
- **2. ACTORS / CURRENCIES / ANCHOR:** actors = `π₁(X)`, `π₁(X_geom)`, `Gal(k̄/k)`, `X(k)`, splittings up to conjugacy. `[bits]` `encCNF`/`encNat`/`encBool` (profinite encodings unpriced at CNF code level); `[actions]` degree-`k` evaluator (none supplied); `[count]` `|Sec(π₁(X)/Gal(k̄/k))/conj|` vs `SharpSAT C` (separate, never summed); `[precision]` granularity 1, additive 0 at `2^(n−1)±1`; `[other]` `[isomorphism class]`, `[conjugacy]`. Pinned anchor = `q ≤ SharpSAT C` / Theorem 58.2 `N = 2^n`, **not** section bijectivity.
- **3. EXISTENCE-VS-MULTIPLICITY MAP:** OR/existence = existence of a section splitting / existence of `π₁(X) ≅ π₁(Y)`; exact multiplicity = finite `|X(k)|` / section conjugacy classes (finite by Faltings for `g ≥ 2`, no uniform polynomial-time bound); no `2^(n−1)` counterpart; OR collapses distinct assignments to point/isomorphism classes, never ordering the `#SAT` fiber.
- **4. PROPOSED FIX / MECHANISM / THEOREM:** ordinary refusable term `MyBond115_Anabelian_geometry_01` = `SECTION-RECONSTRUCTION FINGERPRINT BOND`: `[isomorphism class of profinite π₁(X) with Gal(k̄/k)-action] ≡ [conjugacy classes of splittings of 1 → π₁(X_geom) → π₁(X) → Gal(k̄/k) → 1] → [X(k)]`. Typed bond (Fig 12 :46; Operators :75) is equality/injectivity, structurally `CanonicalFingerprint103`/`EQMemP48`, NOT `OrderPredicate110`; room 66 `RELATEDNESS ≠ EXCHANGEABLE-CURRENCY-BOND`. Target slot (A) `hAbs`. Typed Lean-shape placeholder: `def MyBond115_Anabelian_geometry_01 (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop := ∃ k, ∃ D : CNF ℕ × ℕ → Bool, ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧ ∀ C q, D (C,q)=true ↔ q ≤ SharpSAT C` (specification only; 0 `.lean` declarations). Composition target: A-side granularity-1 lower-bound principle.
- **5. WHY THE FIX WORKED (load-bearing property):** profinite anabelian reconstructibility gives equality/injectivity of curve and rational points; preserved under arbitrary CNF encoding? **NO** (C14: no polynomial-degree `C ↦ X_C` with `|Sec| = #SAT(C)`); preserved under S1/S2 relativization, natural proofs, algebrization? **NO** (C1/C7/C9). Effects that travel (Fig 6 :30): equality/injectivity only. Causes that do NOT travel: profinite topology, cusp inertia, p-adic Hodge periods, decomposition groups, Galois cohomology, Grothendieck–Teichmüller group.
- **6. BANKED WALL OVERCOME:** **NONE.** Exact failing terms: `eqOnly_adversary_no_halving` (`FrontierThreshold110.lean:486`) + `eqOnly_halving_failing_term` (:451); C40 EqualityToOrderRequiresExponentialAnchorCover; C46 AdaptiveRigidTieQueriesDoNotSplitTheCountRange; C14 CodeLevelNonBlackBox; C1/C7/C8/C9; Theorem 58.2 `N = 2^n`; C48.
- **7. PRICE:** `[actions]` unpriced (no degree-`k` section evaluator; forced constant-curve encoding gives constant `|Sec| = r`); `[bits]` unpriced above `q1(d) = 8d+32`; `[precision]` additive 0 fixed [A], equality only; `[sign_collisions]` ≥ 1 on `tautFamily113 n` vs `forceFamily113 n`; `q1/q2` bar **FAIL**.
- **8. TYPED LEAN-SHAPE SPEC + GUARD:** `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 0 = 0` ⇒ `INERTNESS-EqualityOnlyReconstruction115`.
- **9. FALSIFIER AND ROUND TRIP:** exact falsifier pair = map `tautFamily113 n` (`SharpSAT = 2^n`) and `forceFamily113 n` (`SharpSAT = 1`) to the same fixed hyperbolic curve `X_0/ℚ`; `|Sec(π₁(X_0)/Gal(ℚ̄/ℚ))/conj| = r` on both, so any `D(C,q) ↔ q ≤ |Sec|` returns the same bit at `q = 2` for `n ≥ 2` while `q ≤ SharpSAT` differs (C3/C4/C14/C46). Monty-Hall fractional coverage search only [B]: YES. Round-trip gap `R_T`: unpriced; total loss of count ordering. No figure line governs the existence of a polynomial-degree CNF→curve count encoding (Ground Maintainer gap).

**D1–D5 (before booking status):** D1 bucket (iv) named absence. D2 exact finite ground: `SURVIVES-FINITE` on the equality/injectivity half only (e.g. genus-2 curve `y² = x⁵ − x` over ℚ: finite rational points, section bijection is equality), **never promoted to proof**. D3 shadow: falsified as a relativizing receipt in folklore (`P^A = NP^A, PP^A ≠ P^A`) and Beigel 1994 (`Δ₂P^A ⊄ PP^A`); Lemma 56.1 forces a non-relativizing component absent here. D4: guard product `0`, exact failing terms above. D5: no kernel receipt; `gln` `Results.section_conjecture_theorem := sorry`. **BOOKED STATUS: `INERTNESS-EqualityOnlyReconstruction115`.**

### 2.2 `MyBond115_Anabelian_geometry_02` — toward (B) `hPP : PEqNP40 → PPEqP43` / typed atom (iii) `OrderPredicate110`

- **1. FIELD / SUBSTRATE:** Anabelian geometry; specific use case = mono-anabelian algorithmic restoration (Mochizuki, *Topics in Absolute Anabelian Geometry* I–III 2012/2013/2015; Hoshi 2016) + gln `AnabelianGeometry/CoveringTowers` (`Defs.lean`, `Statement.lean`, `LiftingMain.lean`), `SectionConjecture/Hurwitz`, `SectionConjecture/GenusInequality`, `TameKummerData/FreeProPTower.lean`; tame cover degree / pro-p tower section count. `closure(Γ115)` [D] = strict Belyi type over number/local fields, tame finite étale / pro-p covers. Fixed tolerance `E = 0` [A].
- **2. ACTORS / CURRENCIES / ANCHOR:** actors = covering towers `X' → X`, pro-p surface groups `Δ`, tame fundamental groups, cusp inertia, Hurwitz/GenusInequality degree `d`, Kummer data. `[bits]` `encProd encCNF encNat` + tower presentation (unpriced); `[actions]` degree-`k` tower evaluator vs exponential enumeration; `[count]` cover index `d` / genus `g' = 1 + d(g−1) + …` vs `SharpSAT C` (separate); `[precision]` granularity 1 additive 0 required; `[other]` `[ramification]`, `[cusp inertia]`. Pinned anchor = `q ≤ SharpSAT C` / Theorem 58.2, **not** Riemann–Hurwitz genus.
- **3. EXISTENCE-VS-MULTIPLICITY MAP:** OR/existence = existence of a finite étale cover with given monodromy / pro-p subgroup of index `d` / section unramified outside `S`; multiplicity = cover degree or branch count; no `2^(n−1)` boundary; existence collapses the `2^n` assignment fiber to a single index.
- **4. PROPOSED FIX / MECHANISM / THEOREM:** ordinary refusable term `MyBond115_Anabelian_geometry_02` = `TAME-TOWER SECTION-COUNT THRESHOLD BOND`: `[tame cover / pro-p tower reconstruction] ≡ [cover degree d / section-tower count] → [decider D(C,q) ↔ q ≤ SharpSAT C]`. Room 66 typed bond check: `[cover index]` does not exchange for `[count of satisfying assignments]` at granularity 1, fixed degree `k`, `Set.univ`. Target slot (B) / atom (iii). Typed Lean-shape placeholder: `def MyBond115_Anabelian_geometry_02 (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop := OrderPredicate110` (specification only; 0 `.lean` declarations). Composition targets `NonRelativizingSignPreservingUpperBond56`, `CountLevelNegation67`, `OrderPredicate110` — all uninhabited in `closure(Γ115)`.
- **5. WHY THE FIX WORKED:** mono-anabelian restoration is constructive but only on strict Belyi-type hyperbolic curves and in isomorphism/existence currency; Riemann–Hurwitz governs cover degree, not `#SAT`. Arbitrary encoding? **NO** (C14). S1/S2/natural proofs/algebrization? **NO** (C1/C5/C7/C9). Effects that travel: only injectivity; cover adjacency/section incidence do NOT travel into C14/C31/C40/C46. Causes that do NOT travel: pro-p freeness, Magnus algebra, Dwork lemma, p-adic uniformization, cuspidalization, Belyi maps, Kummer data.
- **6. BANKED WALL OVERCOME:** **NONE.** Exact failing terms: C2 SignExactAtHalf_2^(n−1)_AdditiveHalfWidth<1/2; C3 FixedCostIndex_k; C4 MultiplicityFaithful_IntegralConstructive; C5 TP_PreservedAtEveryDownstreamQuotient; C14 CodeLevelNonBlackBox; C40; C46; Theorem 58.2 `N = 2^n`; S1 folklore + S2 Beigel 1994 + Green 1993 / Rothe 1999 Thm 4.12.
- **7. PRICE:** `[actions]` Ω(`2^n`) for cover/section enumeration; `[bits]` ≥ `2^n(1+⌈log₂ 2^n⌉)` (Theorem 58.2), above `q1(d)=8d+32` / `q2(d)=2d+8`; `[precision]` additive 0 [A], polarity-blind index; `[sign_collisions]` ≥ 1 on `tautFamily113 n` vs `forceFamily113 n` (`2^n − 1` count gap); `q1/q2` bar **FAIL**.
- **8. TYPED LEAN-SHAPE SPEC + GUARD:** `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 0 = 0` ⇒ `OUT-OF-REACH` with exact price.
- **9. FALSIFIER AND ROUND TRIP:** any scalar determined by cover degree or genus is invariant under the polarity/padding difference between `tautFamily113 n` and `forceFamily113 n`; `D(C,2)` agrees on both for `n ≥ 2` while `SharpSAT` is `2^n` vs `1` (exact polarity erasure, same shape as `relaySpanning_failing_term` in `composition_113.md`). Monty-Hall fractional coverage search only [B]: YES. `R_T` = Ω(`2^n`) actions / ≥ `2^n(1+⌈log₂ 2^n⌉)` bits. No figure line governs the concrete degree of a hypothetical polynomial-degree mono-anabelian count encoder (Ground Maintainer gap).

**D1–D5 (before booking status):** D1 bucket (iv) named absence / `OUT-OF-REACH`. D2: `SURVIVES-FINITE` on small tame cover/genus lists only, no threshold at `2^(n−1)±1`; never promoted to proof. D3: falsified in folklore (`hPP` false), Green/Rothe (`PP^A ⊄ P^{C_=P^A}`), Beigel 1994; survival in Beigel1994 is compatibility/search only ([B], C19). D4: guard product `0`, exact failing terms above. D5: no kernel receipt; `gln` `:= sorry` is not a receipt. **BOOKED STATUS: `OUT-OF-REACH`.**

## 3. Deeper subcases (>= 2, from the field's own linked sub-topics)

| subcase | exact source title | one-line effect-term shape | (function, Fig-13 cell) | P1–P10 touch / status |
|---|---|---|---|---|
| `Subcase115_MonoAnabelian_AlgorithmicRestoration` | Wikipedia "Anabelian geometry" §Mono-anabelian geometry; Mochizuki *Topics in Absolute Anabelian Geometry* I–III (2012/2013/2015); Hoshi *Introduction to mono-anabelian geometry*; gln `AnabelianGeometry/Foundations`, `PadicSection` | constructive reconstruction of curve/ground field from profinite `π₁` (equality/injectivity), no order output | `COMPUTE` / `space+network` (taxonomy row absent; dated addendum owed) | P1/P3/P4/P5/P6/P9 fail; `INERTNESS-EqualityOnlyReconstruction115` |
| `Subcase115_CombinatorialAnabelian_Cuspidalization` | Wikipedia §Combinatorial anabelian geometry; Mochizuki 2007 / 2010; Hoshi–Mochizuki 2012–2013; gln `SectionConjecture/CuspInertia`, `Hurwitz`, `GenusInequality` | combinatorial incidence/inertia → scheme reconstruction; cover adjacency does not travel into C14/C31/C40/C46 | `CONNECT` / `space+network` | P1/P3/P4/P5 fail; `REFUTED-with-exact-term` (polarity/incidence erasure) |
| `Subcase115_BirationalAnabelian_Pop1994` | Wikipedia §External links: Pop (1994), *On Grothendieck's conjecture of birational anabelian geometry*, Annals of Math 139(1):145–182; gln `SectionsAndComplements.BirationalConjecture` | function field reconstructed from absolute Galois group; valuation-theoretic equality only | `MODEL` / `time+spectrum` + `space+spectrum` | P1/P3/P4/P5 fail; restricted birational closure [D]; `INERTNESS-EqualityOnlyReconstruction115` |
| `Subcase115_TameKummerData_ProPTower` | gln `TameKummerData/FreeProPTower.lean`, `DworkLemma.lean`, `MetabelianMagnusModel.lean`; `CoveringTowers/Defs.lean`, `Statement.lean`, `LiftingMain.lean`; `ProPReciprocityLaw` | pro-p tower index / tame fundamental group; OR/existence + degree currency, exponential enumeration | `COMPUTE`/`CONNECT` / `space+network` | P1/P3/P4/P5/P9 fail; C2/C3/C4/C5/C14/C40/C46; `OUT-OF-REACH` |

## 4. Semantic audit against the exact bottleneck

**Question (a) — equality/injectivity half we already have:** anabelian geometry lands here **semantically, but with `NOVELTY = 0`**. Mochizuki's theorem (`π₁(X)` with Galois action determines hyperbolic `C`) and the section-conjecture shape (`X(k) ↔ Sec(π₁(X)/Gal(k̄/k))/conj`) are fingerprint/injectivity statements of the same effect shape as `CanonicalFingerprint103` and `EQMemP48`. By room 66, `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66`; no new atom enters `closure(Γ115)`.

**Question (b) — order/comparison/effective polynomial-time half we lack:** **NO CONTRIBUTION.** `OrderPredicate110` / `PPSubsetPCeqP48 ≡ thresholdComparisonEQ49` requires a deterministic degree-`k` decider `D(C,q) ↔ q ≤ #SAT(C)` at granularity 1, additive 0, on arbitrary 3-CNFs. Anabelian section sets are point-existence/cardinality objects over a restricted hyperbolic closure; cover degrees and genera are OR/existence/degree scalars. `eqOnly_adversary_no_halving` and Theorem 58.2 `N = 2^n` full-read floor block converting equality/injectivity into a count sign.

**Four forbidden currencies:** (1) richer oracle/free counts — any section count that carries `#SAT` would be an oracle/free count (C14/C40); (2) super-polynomial size — cover/section/trace enumeration is Ω(`2^n`) actions and ≥ `2^n(1+⌈log₂ 2^n⌉)` bits (Theorem 58.2); (3) approximation/randomness — additive `0` and half-width `< 1/2` at exact `2^(n−1)` fixed [A], no approximate section count qualifies (C2); (4) different model — profinite/Galois cohomology over hyperbolic curves is not the `CNF ℕ` / `SharpSAT` / `ComputableInPolyDeg` substrate; constructing `C ↦ X_C` with `#X_C(k) = #SAT(C)` is precisely the unpaid bond (C14/C32).

**`gln` receipt check (explicit):** `Challenge.lean` `Results.section_conjecture_theorem` is a giant conjunction including `SectionsAndComplements.SectionConjecture`, `SectionsAndComplements.OpenConjecture`, `SectionsAndComplements.BirationalConjecture`, and `MainClauses.AnabelianReciprocity.*` clauses — and it **ends in `:= sorry`**. It is a conjecture statement, not a receipt. Although `AnabelianGeometry/SectionConjecture/Statement/Main.lean` derives `SectionsAndComplements.sectionConjecture` via `sectionConjecture_good ...`, that file sits inside the same `Challenge.lean` corpus where many top-level theorems are declared `:= sorry` (e.g. `ext_ev`, `ev_update_self`, `riemann_hypothesis_standard_and_pairs`) and no `EXIT=0` / trio-only axiom audit exists in `closure(Γ115)`. Wikipedia's 29 Dec 2026 note that the demonstration was "verified by Andrew Sutherland" is secondary reporting, never a kernel receipt (Fig 2 :40, D5).

**Plain semantic verdict:**
- `OrderPredicate110`: **NOT SUPPLIED / NOT ADVANCED** (REACHABILITY = 0; equality/injectivity effect only).
- `hAbs` (`#3SAT ∉ FP`): **NOT SUPPLIED** (no granularity-1 non-relativizing/non-natural/non-algebrizing lower-bound principle; NOVELTY = 0 vs `CanonicalFingerprint103`/`EQMemP48`).
- `hPP` (`PEqNP40 → PPEqP43`): **NOT SUPPLIED** (no sign-preserving polynomial-time threshold comparator; `OUT-OF-REACH` by C2/C3/C4/C5/C14/C40/C46 + Theorem 58.2; shadow-falsified in folklore and Green/Rothe worlds).

## 5. Real-world counterparts, real solutions, and how they got around needing our bond

| counterpart | real version of shape | real solution (opened source) | `blocking_term` / `escape_circumstance` |
|---|---|---|---|
| `RWC1_Neukirch_Uchida_1969` | Number fields `K ≅ L` iff `Gal(K̄/K) ≅ Gal(L̄/L)` | Neukirch, Ikeda, Iwasawa, Uchida 1969 via local-field characterization + class field theory (Wikipedia "Anabelian geometry", lead; primary not opened) | `C40 + C46`; escaped by restricted isomorphism/existence closure [D], never an order on `#SAT` |
| `RWC2_Mochizuki_1996_Nakamura_Tamagawa` | Hyperbolic curve `C` over number field `K` (`2−2g−n < 0`) determined by `π₁(C)` with Galois action | Nakamura–Tamagawa (affine) + Mochizuki 1996 *J. Math. Sci. Univ. Tokyo* 3(3):571–627; local-field results Mochizuki 2003 (Wikipedia §Formulation, notes 1/5/7) | `C14 + C4 + Theorem 58.2`; escaped by hyperbolic closure [D] + isomorphism injectivity, no CNF→curve count encoding |
| `RWC3_Pop_1994_Birational` | Function fields reconstructed from absolute Galois group | Pop 1994 *Annals of Mathematics* 139(1):145–182 via valuation/division-algebra reconstruction (Wikipedia §External links) | `C3 + C4 + C14`; escaped by birational closure [D] + equality target |
| `RWC4_Grothendieck_Section_Conjecture_and_gln` | `X(k) ↔` conjugacy classes of splittings of `π₁(X) → Gal(k)` for `g ≥ 2`, `k` f.g. over ℚ | Grothendieck 1983 letter to Faltings; Wikipedia "Section conjecture" (`oldid=1394033397`) reports 29 Dec 2026 gln demonstration + Lean formalization; gln `Statement/Main.lean` has `sectionConjecture_good ...`, `Challenge.lean` `Results.section_conjecture_theorem := sorry` | `C2 + C40 + C46 + Theorem 58.2 + ':= sorry'`; escaped via point-existence/conjugacy/finiteness (Faltings) in hyperbolic closure [D], not a threshold decider |
| `RWC5_MonoAnabelian_Hoshi_Mochizuki_2012_2015` | Algorithms producing curve + ground field from `π₁` on strict Belyi type | Mochizuki *Topics in Absolute Anabelian Geometry* I–III (2012/2013/2015); Hoshi 2016 survey (Wikipedia §Mono-anabelian geometry, notes 8–11) | `C2 + C3 + C5 + C14 + Theorem 58.2`; escaped via strict Belyi type closure [D] + isomorphism-class output |

**Fig 6 :30 effect-shape transfer test.** Verbatim rule: `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."` Effects that travel: injectivity / equality-of-isomorphism-classes / section existence ↔ rational points (into `CanonicalFingerprint103` / `EQMemP48` shape only). Effects that do **NOT** travel into circuit query topology `C14`/`C31`/`C40`/`C46` or `q ≤ SharpSAT C`: cover adjacency, section conjugacy, cusp inertia, covering-tower degree. Causes that do not travel: profinite topology, p-adic Hodge periods, Dwork lemma, Magnus algebra, Grothendieck–Teichmüller group, class field theory. **Verdict: only into injectivity, never into the order/comparison/effective polynomial-time half.**

## 6. Four-world shadow profile (`papers/face_census_103.json` /shadow_worlds, verbatim)

| world | exact profile | reading for room 115 |
|---|---|---|
| `Beigel1994` | `hAbs TRUE and hPP TRUE simultaneously (compatibility; no world falsifies both, room 87 finding)` | compatibility; survival is search-only [B]/C19, never evidence for a receipt |
| `PSPACE_oracle` | `hAbs FALSE (#P^A subseteq FP^A), hPP survives` | falsifies any hAbs-leaning reconstructibility lower bound as a relativizing receipt |
| `folklore_oracle` | `hAbs survives, hPP FALSE (P^A=NP^A, PP^A != P^A)` | falsifies any hPP-leaning tower-to-threshold lift as a relativizing receipt |
| `Green_Rothe` | `hAbs survives, hPP via PP subseteq P^{C_=P} FALSE (PP^A not subset P^{C_=P^A})` | fourth-world falsifier (C37) for equality-to-order aggregation |

Both bonds are relativizing reconstructibility/combinatorial procedures; their oracle lifts `T^A` are falsified as receipts in PSPACE / folklore / Green–Rothe, with Lemma 56.1 forcing a non-relativizing component that anabelian geometry does not supply.

## 7. `SUPPORT × REACHABILITY × NOVELTY` guard, all-16-figure compliance, Fig 6 :30 shape rule, five-failures audit

**Guard.** `MyBond115_Anabelian_geometry_01`: `1 × 0 × 0 = 0` ⇒ `INERTNESS-EqualityOnlyReconstruction115`. `MyBond115_Anabelian_geometry_02`: `1 × 0 × 0 = 0` ⇒ `OUT-OF-REACH`. Constraint signature: C1, C2, C3, C4, C5, C7, C8, C9, C14, C31, C32, C40, C46, C48, Theorem 58.2 `N = 2^n`, room 66 `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66`. `SUPPORT = 1` records real solved reconstructibility theorems; `REACHABILITY = 0` records exact failing terms; `NOVELTY = 0` records duplication of the existing equality-only fingerprint shape. Any zero ⇒ no candidate minted.

**All-16-figure verbatim compliance (13 figures + Fig 14 + Operators + Symbols, from `watson/FIGURES_TEXT.md`):**

| row | governing line (verbatim, `Fig N :line`) | application in room 115 |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | (A) and (B) graded per bond and per subcase; ground = `FrontierThreshold110` kernel relations + opened Wikipedia/gln text; no aggregate "anabelian helps" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | anchor `q ≤ SharpSAT C` / `OrderPredicate110` / Theorem 58.2; Wikipedia report + gln statement share one evidence pool, counted once |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can." | coverage gap → 9-slot generation → D1 → D2 → D3 → D4 → D5; any hPP reading below C40/C46/Theorem 58.2 is a reading of nothing |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Tether relations invariant while actors shift to profinite groups/covers; `R_T` = total loss of count order / Ω(`2^n`) actions; 0 crossings |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | two `MyBond115_*` terms bound before testing; neither settled by ground; MANUFACTURE refused |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." | `closure(Γ115)` [D]; `CROSSES = 0`, 0 atoms imported; **effects travel, causes do not**: only injectivity travels into our ledger |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | differs from `composition_113` and `conjunction_112` by the verified 0-row coverage gap |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." | refusals formal on `closure(Γ115)` only, never impossibility in the unclosed universe [D] |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] splits equality vs order and statement vs receipt; [B] fractional coverage search only; kernel relations/shadow worlds are witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | 9-slot template, `closure(Γ115)` and fixed budget are conventions; `INERTNESS`/`OUT-OF-REACH`/`CROSSES = 0` are closure-relative verdicts |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | habitat = two Wikipedia articles + gln `AnabelianGeometry` folder, `Statement/Main.lean`, `FundamentalGroups.lean`, `Challenge.lean` + imported corpus ledger |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :97 "This is not an analogy. Chemistry hit it first: silver fulminate and silver cyanate have the same composition and different properties, which is what forced" ; :117 "isomer. Same atoms, different bond, different substance." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | two typed bonds graded separately; room 66 `RELATEDNESS ≠ EXCHANGEABLE-CURRENCY-BOND`; `[bits]`, `[actions]`, `[count]`, `[precision]` never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | viable in-closure paths from anabelian reconstructibility to `OrderPredicate110` = 0; named absences |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | existence/section, equality/isomorphism, cover-degree and exact-count/threshold readings kept separate; `X(k) ↔ Sec/conj` is not `#SAT(C)`; gln statement is not a receipt |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | `⇒` requires a new inhabitant (none); `≡` class equalities (`OrderPredicate110 ↔ PPEqP43`) are not typed bonds; `¬` books `CROSSES = 0`; unpaid price = `2^n` fiber / full-read floor |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Γ115)` formal condition [D]; `R` per object slot (2 bonds + 4 subcases), never aggregated |

**Explicit "no line governs this quantity" entries (Ground Maintainer, `watson/LOCAL_PRACTICE.md` :3):** (1) whether an unrelativized polynomial-degree CNF→hyperbolic-curve encoding with `#X_C(k) = #SAT(C)` exists; (2) the concrete degree `k` of a future kernel threshold witness; (3) the choice of which real-world field to self-insert (the shape rule governs admission, not vocabulary).

**Fig 6 :30 shape rule (explicit).** Effects travel, causes do not. Only the equality/injectivity effect of profinite reconstruction travels into our existing `CanonicalFingerprint103` / `EQMemP48` slot; cover adjacency, section conjugacy and cusp inertia do not travel into `C14`/`C31`/`C40`/`C46` circuit query topology or `q ≤ SharpSAT C`.

**Five named failures audit (`watson/WATSON_Custom_GPT.md`; room 69 §9).**
1. *Rooms that rename a closure*: no re-run of rooms 110/112/113; a previously 0-row field with a new residual.
2. *The anchor read too narrowly*: kernel receipts, opened published/Wikipedia/GitHub text with provenance grades, `:= sorry` statement-not-receipt, and secondary verification reporting each graded at its own anchor; none conflated.
3. *Inert vocabulary*: every framework term names a figure/step and decides a slot; field-local causes excluded from the effect cast.
4. *Pricing that is descriptive*: every price names unit/count/source or is "unpriced" with the missing factor; `[bits]` and `[actions]` never summed.
5. *Repetition as traction*: one loop on the new field closure; 2 distinct fully bound bonds + 4 distinct deeper subcases + 5 distinct real counterparts, each independently graded; `CROSSES = 0` honestly.

## 8. MANUFACTURE decision, negative carving, and explicit no-receipt statement

**MANUFACTURE = REFUSED.** No genuine new import path survives D1–D5 (both bonds score guard product `0`), so this room negative-carves with exact terms rather than manufacturing a Fig 5 :65 receipt term:
- `REFUSAL-115-EQUALITY-ONLY-RECONSTRUCTION` — profinite reconstructibility / section bijection is an equality-injectivity effect shape (`CanonicalFingerprint103` / `EQMemP48`), not an order predicate; C40/C46/C14 + `eqOnly_adversary_no_halving` + Theorem 58.2.
- `REFUSAL-115-CONJECTURE-NOT-RECEIPT` — gln `Results.section_conjecture_theorem := sorry` and Wikipedia's secondary report do not supply a kernel receipt in `closure(Γ115)`; D5.
- `REFUSAL-115-TAME-TOWER-COUNT-OUT-OF-REACH` — tame/pro-p cover degree and genus are OR/existence/degree currencies; Ω(`2^n`) enumeration price exceeds `q1`/`q2`.

**Explicit no-receipt / no-crossing statement.** `CROSSES = 0`. This room produced **0 Lean kernel receipts, 0 `.lean` declarations, 0 axioms, 0 `sorry`/`admit` edits, 0 new ground scripts, 0 new atoms in `closure(Γ115)`, 0 edits to existing files, 0 git commands, and no `REMAINING_TASKS.md` touch**. It claims **no `P = NP`, no `P ≠ NP`, no `#3SAT ∉ FP`, no `#3SAT ∈ FP`, no `hAbs`, no `hPP`, no `PPEqP43`, no `OrderPredicate110`, and no `PPSubsetPCeqP48`**, and makes **no claim that anabelian geometry cannot help outside `closure(Γ115)`**. The verdict is semantic and closure-relative: against our exact bottleneck, anabelian geometry's reconstructibility is an equality-only fingerprint with `NOVELTY = 0` and `REACHABILITY = 0`, and its `gln` clause `:= sorry` is a conjecture statement, not a receipt.

**Deliverables (disjoint only):** `papers/anabelian_115.json`, `papers/anabelian_115.md`. Circle.
