# ROOM GL-2 — provenance read: Selman upstream body + CryptomaniaChain consumption

```
## ROOM GL-2 - provenance read: Selman upstream body + CryptomaniaChain consumption (GL-1 row 47)

- DECIDES: document verification on ONE provenance item - GL-1 rows 2-4 (Selman three grades, SPEC-GRADE-HYPOTHESIS) rest on correspondence citations in CryptoChainSpec.lean:9-21 to upstream PaperLib.Computability.Complexity.OneWayFunctions.Selman (google-deepmind/formal-papers, pinned revs) + tether-lean CryptomaniaChain.lean consumption (record Run 1266 strain: this repo RUN 1266 is meta-halting loop, no Selman mention opened). TASK in order: (1) fetch/open upstream Selman module body at pinned rev (name rev from CryptoChainSpec/lakefile/pin files in PvNP-Lean lane) and tether-lean CryptomaniaChain body if publicly fetchable (else stamp NOT SEARCHED for that body, never ABSENT); (2) per cited theorem (exists_polyTime_preimage_solver, IsAverageCaseOneWay.not_pEqNP, IsWorstCaseOneWay.not_pEqNP, IsLengthWorstCaseOneWay.not_pEqNP, Selman equivalence statement) quote verbatim + match against CryptoChainSpec citation wording (name/statement/grade); stamp per row CONFIRMED (body matches citation) / MIS-CITED (body differs, diff quoted) / NOT SEARCHED (body unreachable, route named). FENCES: verification only - no new theorem claimed, no premise supplied (hypothesis grade unchanged either way); two grades never merged; NOT FOUND/NOT SEARCHED never ABSENT; no P/NP claim; route ceiling; kernel arbiter not invoked (document read, no build). HONEST CEILING before search: PROVENANCE-ASSESSED-IN-OPENED-SOURCES with per-row stamps. A = B -> do not run it.
- HOURS: low (fetch+compare; priced below any buildable row).
- PRIOR CASE: GL-1 1763 rows 2-4 + row 47 strain, CryptoChainSpec 1390 header lines 9-21, Run 1388 barrel note, route ceiling.
- ANALOGUE: checking a footnote against the cited edition [actors / currency / anchor = verifier / statement match / Selman rows].
- LIMIT: document-only, no kernel build (unless pin files require reading build config only), no claim; scratch/clone under C:/Users/Admin/Documents/PvNP-thread/ only, no vendoring into repo.
- Closure searched: Selman/CryptomaniaChain provenance bodies alone.
- Atom hoped for: per-row provenance stamps, never a supplied premise.
- Artifact: `papers/room_gl2_provenance_selman.md`.
- Status: REGISTERED / OPEN / UNBANKED.
```

Scope line (kept intact): NO P=NP OR P!=NP CLAIM; no lower bound against any circuit class attempted or banked (ROUTE CEILING); the two grades are never merged; every conditional premise stays formally open; the kernel is the arbiter — **not invoked in this room (no build)**. This file writes ONLY its own artifact; it appends to no record, commits nothing, vendors nothing into the repo, and opens no room. Scratch bodies live only under `C:/Users/Admin/Documents/PvNP-thread/gl2/`.

## 1. QUESTION

For each theorem named in `lean/CryptoChainSpec.lean` lines 14–25 (the correspondence citation behind GL-1 rows 2–4), does the body at the lane's pinned upstream rev carry that name with that statement at that grade — and does the tether-lean `CryptomaniaChain.lean` consumption body cited there (GL-1 row 47) open publicly and delegate to those upstream theorems as cited? Per cited item, exactly one stamp: **CONFIRMED** (body matches citation name+statement) / **MIS-CITED** (body differs, diff quoted) / **NOT SEARCHED** (body unreachable, route+status named, never ABSENT).

**HONEST CEILING (stated before the search, as registered):** `PROVENANCE-ASSESSED-IN-OPENED-SOURCES` with per-row stamps + rev hashes. No existence claim beyond the opened bodies; verification only — no new theorem claimed, no premise supplied, hypothesis grade unchanged either way.

**Route ceiling throughout:** no circuit bound is banked, attempted, or implied; `PEqNP` / OWF-existence statements below are quoted upstream conditions, never corridor claims.

## 2. A ≠ B CHECK

- **A** = this room: fetch the pinned upstream bodies + the public consumption body, quote each named signature verbatim, and stamp name+statement+grade match per item (section 8), with diffs quoted where they differ.
- **B** = any precedent re-run: re-building either lane, re-deriving a Selman theorem, re-auditing axiom profiles by compilation, or re-stamping GL-1 rows from their correspondence citations without opening the bodies. None of that is done here (no build invoked; GL-1 stamps are cited, not re-derived).

Outcomes differ checkably (CONFIRMED / MIS-CITED with diff / NOT SEARCHED per item, at named rev hashes), so A ≠ B and the room runs. Rule 11 gates are stated in section 11 (NEXT PIECE); no room is opened here.

## 3. CENSUS — sources searched, with URLs / statuses

Actors / currency / anchor for the census: actors = lane pin files, upstream bodies, consumption body, 1992 article page / currency = rev hashes, HTTP statuses, quoted signature lines / anchor = the pinned revs named in section 3.1.

### 3.1 Lane pin files (local reads, this pass)

- `PvNP-Lean/lean/lakefile.toml`:16–26 — `FormalPapers`, `rev = "v4.36.0"`, `git = "https://github.com/google-deepmind/formal-papers"`, comment naming `OneWayFunctions/Basic+Selman` and "the revs identical to tether-lean's pins" (Run 1392/1393).
- `PvNP-Lean/lean/lake-manifest.json`:113–124 — FormalPapers `"rev": "73c76b4ba5589d4214cc55baeacc7d3984d29c86"`, `"inputRev": "v4.36.0"`.
- `PvNP-Lean/lean/lean-toolchain`:1 — `leanprover/lean4:v4.36.0`.
- `PvNP-Lean/lean/CryptoChainSpec.lean`:14–29 and :101–108 — the citation wording under test (quoted section 6.0).
- `PvNP-Lean/papers/room_gl1_answer_inventory.md` rows 2–4 (:99–101), row 47 (:144), provenance strain (:47) — the rows this room verifies.
- `PvNP-Lean/papers/room_registrations.md` ROOM GL-2 (:2286–2296), Common Rules 10/11 (:2309–2310); `OWF_WORKING_METHOD.md` line 70 (Run 1763 GL-1 close, Run 1764 GL-2 registered).
- Local tether-lean lane copy: `decode/LeanReceipts/lakefile.toml`:16–24 (FormalPapers `v4.36.0`, "Run 1266 / chaincert", consumed by `LeanReceipts.CryptomaniaChain` only) and `decode/LeanReceipts/lake-manifest.json` FormalPapers rev `73c76b4ba5589d4214cc55baeacc7d3984d29c86` — same pinned rev, read this pass.
- Local materialized upstream copy: `PvNP-Lean/lean/.lake/packages/FormalPapers/PaperLib/Computability/Complexity/OneWayFunctions/Selman.lean` — text identical to the fetched raw body modulo CRLF line endings (normalized equality checked this pass; 858 lines both). Treated as the same pool, not a second witness (§5).

### 3.2 Remote fetches (this pass; bodies saved to scratch only)

| Route | Status | Result |
|---|---|---|
| `https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Computability/Complexity/OneWayFunctions/Selman.lean` | HTTP 200, 46,967 bytes | → scratch `gl2/Selman.lean`, SHA-256 `62FDF9859D6DC34D367A4A9BA2FCCF0F0A748617BB777CEAD48A3C73D74808E2` |
| same rev `…/OneWayFunctions/Basic.lean` | HTTP 200, 29,095 bytes | → scratch `gl2/Basic.lean`, SHA-256 `7E25A7E96F1704BF6215FDDC5171772A9DEA1CE6B9E55E406A1E176F2B1913B8` |
| same rev `…/Complexity/PvsNP.lean` | HTTP 200, 24,787 bytes | → scratch `gl2/PvsNP.lean`, SHA-256 `95D2222D4B45270D3FF3F0A09B7C5FCC0BA7214B08E7D43DBF8AE9BCFD7EAD21` |
| `https://api.github.com/repos/IsaiahN/tether-lean` | HTTP 200 | public repo, `default_branch: main` |
| `https://api.github.com/repos/IsaiahN/tether-lean/commits/main` | HTTP 200 | head `16bdc84ccdd7ea5bbb2444b5455d8390e28c33d9`, committer date 2026-12-14T13:26:47Z → scratch `gl2/tether-lean_main_commit.json` |
| `https://raw.githubusercontent.com/IsaiahN/tether-lean/main/LeanReceipts/CryptomaniaChain.lean` | HTTP 200, 15,771 bytes | → scratch `gl2/CryptomaniaChain_public.lean`, SHA-256 `EB34B2BC0DF0E055492C83120D3C633AFBC75CC1D004F98CDE050C249834F031`; normalized text identical to the local lane copy (`decode/LeanReceipts/LeanReceipts/CryptomaniaChain.lean`) |
| same tether-lean rev `lakefile.toml` / `lake-manifest.json` | HTTP 200 | FormalPapers `rev = "v4.36.0"` / manifest rev `73c76b4ba5589d4214cc55baeacc7d3984d29c86` — the same pinned upstream rev as the PvNP-Lean lane |
| `https://link.springer.com/article/10.1007/BF01374525` (Selman 1992) | abstract opened; body = subscription preview only ("This is a preview of subscription content, log in via an institution") | abstract quoted §6.6; 1992 body NOT SEARCHED at body grade |
| web search (DBLP volume listing; Semantic Scholar record) | search-result grade only | corroborate title / venue / pages `203-221` / DOI `10.1007/BF01374525` as listings; not used as body evidence |

No other remote route was needed: every named body above the 1992 article opened at first fetch. No build was invoked anywhere in this pass.

## 4. TETHER — verbatim, BEFORE any verdict (Fig N :line)

- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence."
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom."

**Rule 11 (verbatim, `papers/room_registrations.md` Common Rule 11):**

> 11. Room gates are Tether criteria, not user whim (Run 1757 correction): a room opens when closure is distinct, DECIDES outcomes differ (A!=B checkable), fifth-failure distinctness stated, shadow stated before search. Keep opening rooms that pass those gates until the queue is exhausted (every route stamped decided/negative/gated-with-reverser). User decision gates only commitments outside corridor discipline (external claims, new habitat census scope beyond opened bodies).

**Rule 10 (verbatim, `papers/room_registrations.md` Common Rule 10):**

> 10. Dependency forcing ≠ supplying; structural exhibition = supplying at its grade (Run 1734 scoped replacement of the blanket Run 1733 form, beside named ≠ paid and spec ≠ receipt). Dependency-forced consequences exhibit necessity, never possession: no audit or synthesis may upgrade a dependency-FORCED edge (limit⇒descent, import⇒fields, crossing⇒atom) to SUPPLIED. But a genuine exhibition (type-instance whose invariants force the outcome, kernel-checked at stated grade with definitions matched) IS supplied at that grade/model and must not be denied supplied status for being "forced". Every room DECIDES declares each outcome stamp DEP-FORCED / SUPPLIED-AT-GRADE / NOT FOUND accordingly.

### Strain tests

1. **Name-match ≠ statement-match (mandatory strain).** A theorem name occurring in the upstream body is never sufficient for CONFIRMED. Each item is stamped only after its signature lines (hypotheses, quantifiers, conclusion, grade predicate) are compared against the citation wording. This strain fires differently per item below: it passes where the upstream docstring+signature carry the cited wording, and it bites where the citation gloss drops hypotheses the signature carries (§6.1 vs §6.2–6.4).
2. **Hypothesis-grade strain (Rule 10).** A per-function implication `IsXOneWay f → ¬PEqNP` exhibits the implication, never an `f`, never `¬PEqNP` unconditionally. CONFIRMED below therefore upgrades only the *provenance* of GL-1 rows 2–4 (correspondence citation → body-verified at the pinned rev), at the unchanged grade SPEC-GRADE-HYPOTHESIS. The premise side (`OWFExists`-shaped exhaustions) stays formally open in every statement quoted.
3. **`¬PEqNP` vs "NOT (P = NP)" (definition strain).** The citation gloss is checked against the opened `PEqNP` definition (§6.5), not against the symbol's suggestive name. If the definition governed a different quantity, the grade rows would be re-censused, not stamped.
4. **Fig 2 :40 — one pool, not two witnesses.** One pool each, counted once: (a) `CryptoChainSpec.lean` header + `lakefile.toml` comment + GL-1 rows 2–4 (same corridor pool); (b) the local materialized `FormalPapers` copy and the local `LeanReceipts` copy vs their public raw counterparts (identical modulo CRLF — same bodies, one witness each); (c) `CryptomaniaChain.lean`'s own header bullets vs its delegation theorems (one file, one pool). The opened upstream/consumption bodies are the *objects checked*, not corroborating witnesses for the corridor's claims about them.
5. **Fig 8 :39 scope.** NOT SEARCHED below names a specific unopened cell (1992 article body; axiom-audit results) with its route and status. Neither cell is ABSENT, and no metaframe result is read as measuring how far any of these bodies is from opening.
6. **Fig 9 :60 applied.** Rev hashes, byte counts, and HTTP statuses are budget/filter objects; the quoted signature lines are the witnesses for the provenance stamps. No tally in section 8 hands down a verdict about any theorem's content.
7. **Fig 6 :21 applied (limited).** This room mints nothing inside the corridor closure: every quoted signature is imported by reading across closures (upstream lane, tether-lean lane, publisher page). A mint-shaped claim ("the corridor can now take the bounded solver as unconditional") would violate this strain and is refused in §8 where the diff appears.

## 5. GRADE FENCE — kept throughout

**CONFIRMED (body-verified provenance)** ≠ SUPPLIED at any grade beyond SPEC-GRADE-HYPOTHESIS ≠ premise discharged. Abstract-grade ≠ body-grade. Opened-body ≠ kernel recheck (no build invoked).

## 6. WORLD — upstream bodies quoted verbatim (per cited item)

Quoted from the scratch fetches at the revs in §3.2 (line numbers = scratch file lines). Corroboration only; stamps are applied in section 8, after the Tether.

### 6.0 Citation wording under test (`PvNP-Lean/lean/CryptoChainSpec.lean`:14–29)

> THE DEFAULT THEOREM'S KERNEL-CHECKED HOME (cited, never re-derived): the conditional's formal object is kernel-checked at tether-lean - the upstream `PaperLib.Computability.Complexity.OneWayFunctions.Selman` (google-deepmind/formal-papers, pinned at the corridor's own revs) carries the bit-by-bit inverter (`exists_polyTime_preimage_solver`: under `PEqNP` every poly-time `f` admits a poly-time preimage solver) and `IsAverageCaseOneWay.not_pEqNP` / `IsWorstCaseOneWay.not_pEqNP` / `IsLengthWorstCaseOneWay.not_pEqNP` (OWF existence -> NOT (P = NP) at all three grades) + Selman's equivalence (Math. Systems Theory 25 (1992), 203-221). The corridor's consumption is banked (tether-lean's CryptomaniaChain.lean, the record's Run 1266; the audit [propext, Quot.sound] or cleaner; the first full barrel build landed at the record's Run 1388).

The same file :101–108 restates the home as: "tether-lean's CryptomaniaChain consumption of `PaperLib.Computability.Complexity.OneWayFunctions.Selman` (the bit-by-bit inverter; `not_pEqNP` at the three grades; Selman's equivalence, Math. Systems Theory 25 (1992))".

### 6.1 `exists_polyTime_preimage_solver` — upstream signature (Selman.lean:622–631)

```
/-- Assuming `PEqNP`, any polynomial-time function `f`, bound `bound`, and target `target` admit a
polynomial-time algorithm `g` that finds a preimage `f (g c) = target c` whenever a preimage of
length at most `bound c` exists. -/
theorem exists_polyTime_preimage_solver (hP : PEqNP) {γ γΓ : Type} {ec : γ → List γΓ}
    {f : List Bool → List Bool} {bound : γ → ℕ} {target : γ → List Bool}
    (hf : ComputableInPolyTime (id : List Bool → List Bool) id f)
    (hbound : ComputableInPolyTime ec unaryUnit bound)
    (htarget : ComputableInPolyTime ec id target) :
    ∃ g : γ → List Bool, ComputableInPolyTime ec id g ∧
      ∀ c : γ, (∃ x : List Bool, x.length ≤ bound c ∧ f x = target c) → f (g c) = target c := by
```

Upstream module header (Selman.lean:41–42) describes it as "`PaperLib.Computability.exists_polyTime_preimage_solver`: $\mathrm{NP}$ membership of bounded prefix-preimage search and polynomial-time preimage inversion under `PEqNP`".

### 6.2 Average-case grade — upstream signature (Selman.lean:780–783) and predicate (Basic.lean:373–378)

```
/-- The existence of an average-case one-way function implies `¬ PEqNP`. -/
theorem IsAverageCaseOneWay.not_pEqNP {f : List Bool → List Bool}
    (hf : IsAverageCaseOneWay f) : ¬ PEqNP :=
  hf.isLengthWorstCaseOneWay.not_pEqNP
```

```
/-- Average-case (cryptographic) one-way function: `f : List Bool → List Bool` is computable in
polynomial time and every probabilistic polynomial-time inverter `F` given
`(f x, unaryOneString x.length)` and random coins succeeds with negligible probability
`avgInversionSuccessProb r F f n < n ^ (-c)` for all sufficiently large `n`. -/
def IsAverageCaseOneWay (f : List Bool → List Bool) : Prop :=
```

### 6.3 Worst-case grade — upstream signature (Selman.lean:765–767) and predicate (Basic.lean:418–425)

```
/-- The existence of a worst-case one-way function implies `¬ PEqNP`. -/
theorem IsWorstCaseOneWay.not_pEqNP {f : List Bool → List Bool}
    (hf : IsWorstCaseOneWay f) : ¬ PEqNP := by
```

```
/-- Worst-case (complexity-theoretic) one-way function: `f : List Bool → List Bool` is computable
in polynomial time, polynomially honest, and cannot be inverted on all inputs by any deterministic
polynomial-time algorithm `g`. -/
def IsWorstCaseOneWay (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (id : List Bool → List Bool) id f ∧
    IsHonest f ∧
    ∀ g : List Bool → List Bool, ComputableInPolyTime (id : List Bool → List Bool) id g →
      ∃ x : List Bool, f (g (f x)) ≠ f x
```

### 6.4 Length-worst-case grade — upstream signature (Selman.lean:750–752) and predicate (Basic.lean:443–450)

```
/-- The existence of a length-aware worst-case one-way function implies `¬ PEqNP`. -/
theorem IsLengthWorstCaseOneWay.not_pEqNP {f : List Bool → List Bool}
    (hf : IsLengthWorstCaseOneWay f) : ¬ PEqNP := by
```

```
/-- Length-aware worst-case one-way function: `f : List Bool → List Bool` is computable in
polynomial time and cannot be inverted on all pairs `(f x, unaryOneString x.length)` by any
deterministic polynomial-time algorithm `g`. -/
def IsLengthWorstCaseOneWay (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (id : List Bool → List Bool) id f ∧
    ∀ g : List Bool × List Bool → List Bool,
      ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) id g →
        ∃ x : List Bool, f (g (f x, unaryOneString x.length)) ≠ f x
```

Namespace note (all of §6.1–6.4): the theorems sit inside `namespace PaperLib.Computability` (file closes `end PaperLib.Computability`), so full names are `PaperLib.Computability.exists_polyTime_preimage_solver`, `PaperLib.Computability.IsAverageCaseOneWay.not_pEqNP`, etc., in module `PaperLib.Computability.Complexity.OneWayFunctions.Selman` — the module the citation names.

### 6.5 `PEqNP` definition (PvsNP.lean:94–98) and Selman equivalence, Lean body (Selman.lean:785–788, 864–868)

```
/-- Universal complexity-class collapse $\mathrm{P} = \mathrm{NP}$: for every carrier `α`, finite
alphabet `αΓ`, encoding `ea : α → List αΓ`, and decision language `L : Set α`, membership
`InNP ea L` implies `InP ea L`. -/
@[expose] def PEqNP : Prop :=
  ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InNP ea L → InP ea L
```

```
/-- Converse direction of Selman's characterization: if `¬ PEqNP`, then there exists a
worst-case one-way function `f : List Bool → List Bool`. -/
theorem selman_worstCaseOneWay_of_not_pEqNP (h : ¬ PEqNP) :
    ∃ f : List Bool → List Bool, IsWorstCaseOneWay f := by
```

```
/-- Selman's characterization: there exists a worst-case one-way function if and only if
`¬ PEqNP`. -/
theorem selman_exists_worstCaseOneWay_iff_not_pEqNP :
    (∃ f : List Bool → List Bool, IsWorstCaseOneWay f) ↔ ¬ PEqNP :=
```

Upstream References (Selman.lean header) lists: "A. L. Selman, "A survey of one-way functions in complexity theory," *Math. Systems Theory* **25** (1992), 203–221." — the bibliographic tag the citation carries.

### 6.6 Selman 1992, publisher page (abstract opened; body preview only)

Bibliographic line (Springer, DOI `10.1007/BF01374525`): "Selman, A.L. A survey of one-way functions in complexity theory. *Math. Systems Theory* **25**, 203–221 (1992)."

Abstract, verbatim:

> In complexity theory a one-way function is defined to be a one-one, honest, function that is computable in polynomial time whose inverse is not computable in polynomial time. We examine relationships between the complexity of functional computational problems and ordinary set recognition problems. The complexity of inverting one-way functions follows from these relationships. Then we survey various forms of one-way functions that have arisen in relationship to some cryptographic investigations and in relationship to the isomorphism problem.

Access state on the same page: "This is a preview of subscription content, log in via an institution" — the article body was not opened in this pass.

### 6.7 Tether-lean consumption body (`CryptomaniaChain.lean`, public main head + local lane copy, identical modulo CRLF)

Import and namespace (:1, :172–175):

```
import PaperLib.Computability.Complexity.OneWayFunctions.Selman
...
namespace CryptomaniaChain

open PaperLib.Computability PaperLib.Computability.Complexity
```

Header bullets (:31–41), abridged to the cited items:

```
- `exists_polyTime_preimage_solver`: THE BIT-BY-BIT INVERTER. Under `PEqNP`,
  every polynomial-time `f` admits a polynomial-time `g` that returns a
  preimage of `target c` whenever one of length at most `bound c` exists - the
  proof builds `g` one bit at a time, querying the prefix-extension decision
  `d (c, u ++ [false])`, `d (c, u ++ [true])` (the standard argument, exactly:
  the inversion-decision language in P, extended bit by bit),
- `IsLengthWorstCaseOneWay.not_pEqNP`, `IsWorstCaseOneWay.not_pEqNP`,
  `IsAverageCaseOneWay.not_pEqNP`: OWF existence -> NOT (P = NP) at all three
  grades, including the cryptographic average-case one,
- `selman_exists_worstCaseOneWay_iff_not_pEqNP`: Selman's equivalence
  (Math. Systems Theory 25 (1992), 203-221).
```

Delegation theorems (signatures and proof terms):

```
/-- **THE CHAIN, DIRECT FORM (average-case grade):** if a cryptographic
(average-case) one-way function exists, then NOT (P = NP). -/
theorem chain_owf_not_pEqNP_avg (h : ∃ f : List Bool → List Bool,
    IsAverageCaseOneWay f) : ¬ PEqNP := by
  obtain ⟨f, hf⟩ := h
  exact hf.not_pEqNP
```
(:184–189)

```
/-- **THE CHAIN, CONTRAPOSITIVE (worst-case grade):** P = NP implies no
worst-case (complexity-theoretic) one-way functions exist. -/
theorem chain_pEqNP_no_owf_worst (hP : PEqNP) :
    ∀ f : List Bool → List Bool, ¬ IsWorstCaseOneWay f :=
  fun _f hf => hf.not_pEqNP hP
```
(:197–201; the length-aware twin `chain_pEqNP_no_owf_lengthWorst` at :203–207 delegates identically to `IsLengthWorstCaseOneWay.not_pEqNP`)

```
/-- **SELMAN'S EQUIVALENCE (the chain's tightness at the worst-case grade):**
a worst-case one-way function exists IF AND ONLY IF NOT (P = NP). -/
theorem chain_selman_iff :
    (∃ f : List Bool → List Bool, IsWorstCaseOneWay f) ↔ ¬ PEqNP :=
  selman_exists_worstCaseOneWay_iff_not_pEqNP
```
(:209–213)

```
/-- **THE BIT-BY-BIT INVERTER:** under `PEqNP`, for every polynomial-time
`f`, every polynomial-time bound, and every polynomial-time target, there is
a polynomial-time `g` with `f (g c) = target c` whenever a preimage of length
at most `bound c` exists. This IS the F**P = F**NP face on the inversion
tasks: the search collapse is derived from the decision collapse. -/
theorem chain_bitByBitInverter (hP : PEqNP) {γ γΓ : Type} {ec : γ → List γΓ}
    {f : List Bool → List Bool} {bound : γ → ℕ} {target : γ → List Bool}
    (hf : ComputableInPolyTime (id : List Bool → List Bool) id f)
    (hbound : ComputableInPolyTime ec unaryUnit bound)
    (htarget : ComputableInPolyTime ec id target) :
    ∃ g : γ → List Bool, ComputableInPolyTime ec id g ∧
      ∀ c : γ, (∃ x : List Bool, x.length ≤ bound c ∧ f x = target c) →
        f (g c) = target c :=
  exists_polyTime_preimage_solver hP hf hbound htarget
```
(:234–247)

Audit tail (:283–301): the section headed "THE AXIOM AUDIT (the acceptance test)" contains only `#print axioms` *commands* (for `chain_*` theorems and, at :294–301, for `exists_polyTime_preimage_solver`, the three `not_pEqNP` theorems, `selman_exists_worstCaseOneWay_iff_not_pEqNP`, `pEqNP_tfae`) — no results are printed inside the opened body.

Header self-label (:9): "# CryptomaniaChain - RUN 1266: THE CRYPTOMANIA-AS-LAW LOOP, THE CERTIFICATION PASS" — the "Run 1266" of the citation is this tether-lean lane's run numbering, not the PvNP-Lean repo record's RUN 1266 (GL-1 §3 strain; disposition in §8 V6).

## 7. READING RULE FOR SECTION 8

Section 6 quotes bodies only; section 8 stamps. Any disagreement between a §6.0 gloss and a §6.1–6.7 signature is carried into §8 as a quoted diff on its own row, never averaged across rows.

## 8. VERDICT TABLE — per-item stamps (name + statement + grade)

Stamp key (exactly one per row): **CONFIRMED** / **MIS-CITED** / **NOT SEARCHED**, per the registration. V-labels are this room's row keys; GL-1 row numbers are the inventory rows each verdict touches.

| # | Cited item (citation source) | Upstream body (rev) | Stamp | Diff / basis (quoted in §6) |
|---|---|---|---|---|
| V1 | `exists_polyTime_preimage_solver` gloss: "under `PEqNP` every poly-time `f` admits a poly-time preimage solver" (`CryptoChainSpec.lean`:18–19; repeated GL-1 row 2) | `PaperLib.Computability.exists_polyTime_preimage_solver`, formal-papers `73c76b4…` (Selman.lean:625–631) | **MIS-CITED** | Name present, direction present, but the gloss is stronger than the signature: upstream requires in addition a poly-time `bound` (`hbound`), a poly-time `target` (`htarget`), a general carrier/encoding (`γ`, `ec`), and concludes only conditional inversion — `∀ c, (∃ x, x.length ≤ bound c ∧ f x = target c) → f (g c) = target c`. The unconditional "every poly-time f admits a poly-time preimage solver" drops all three hypotheses and the bounded-preimage condition. Scope: gloss only — upstream internal uses instantiate `bound`/`target` correctly (Selman.lean:760, :775), and the consumption body states the bounded form correctly (V6). |
| V2 | `IsAverageCaseOneWay.not_pEqNP` — "(OWF existence -> NOT (P = NP) at all three grades)", average grade (GL-1 row 2) | `PaperLib.Computability.IsAverageCaseOneWay.not_pEqNP`, `73c76b4…` (Selman.lean:781–783; predicate Basic.lean:377–383) | **CONFIRMED** | Name, grade predicate, and conclusion match. Upstream docstring states the cited wording verbatim: "The existence of an average-case one-way function implies `¬ PEqNP`." Signature is per-`f` (`(hf : IsAverageCaseOneWay f) : ¬ PEqNP`); the existence gloss is its ∃-unpacking, as the docstring itself reads it. `¬PEqNP` matches "NOT (P = NP)" under the opened definition (§6.5). Provenance of GL-1 row 2's grade theorem: body-verified at SPEC-GRADE-HYPOTHESIS (premise still a hypothesis; strain §4.2). |
| V3 | `IsWorstCaseOneWay.not_pEqNP` — worst-case grade (GL-1 row 3) | `PaperLib.Computability.IsWorstCaseOneWay.not_pEqNP`, `73c76b4…` (Selman.lean:766–767; predicate Basic.lean:421–425) | **CONFIRMED** | As V2: docstring "The existence of a worst-case one-way function implies `¬ PEqNP`."; signature `(hf : IsWorstCaseOneWay f) : ¬ PEqNP`; grade predicate is the honest worst-case one (poly-time + `IsHonest` + ∀ deterministic poly-time `g`, ∃ non-inverted `x`). Row 3 provenance body-verified at SPEC-GRADE-HYPOTHESIS. |
| V4 | `IsLengthWorstCaseOneWay.not_pEqNP` — length-worst-case grade (GL-1 row 4) | `PaperLib.Computability.IsLengthWorstCaseOneWay.not_pEqNP`, `73c76b4…` (Selman.lean:751–752; predicate Basic.lean:446–450) | **CONFIRMED** | As V2/V3: docstring "The existence of a length-aware worst-case one-way function implies `¬ PEqNP`."; signature `(hf : IsLengthWorstCaseOneWay f) : ¬ PEqNP`; grade predicate inverts on pairs `(f x, unaryOneString x.length)`. Row 4 provenance body-verified at SPEC-GRADE-HYPOTHESIS. Order in file (length, worst, average) differs from citation order; order carries no statement content. |
| V5a | Selman equivalence, Lean theorem (`CryptoChainSpec.lean`:21–22 "+ Selman's equivalence"; GL-1 rows 2–4 anchor) | `PaperLib.Computability.selman_exists_worstCaseOneWay_iff_not_pEqNP`, `73c76b4…` (Selman.lean:866–868; converse helper :787–788) | **CONFIRMED** | Name (in upstream header list :47 and docstring), statement `(∃ f, IsWorstCaseOneWay f) ↔ ¬ PEqNP`, and grade (worst-case) all match the cited "equivalence". Consumption restates it as `chain_selman_iff` delegating term-for-term (V6). |
| V5b | Selman equivalence **as the 1992 article's statement** (bibliographic tag "(Math. Systems Theory 25 (1992), 203-221)") | Selman 1992, DOI `10.1007/BF01374525` — abstract opened, body preview-only (§6.6) | **NOT SEARCHED** (body; abstract-grade only) | The opened abstract defines one-way functions ("a one-one, honest, function that is computable in polynomial time whose inverse is not computable in polynomial time") and surveys relationships, but does not state the iff `(∃ worst-case OWF) ↔ ¬PEqNP` in the abstract text opened. The 1992 body was unreachable at subscription preview, so definition-match between the 1992 notion (which includes one-one) and the Lean `IsWorstCaseOneWay` (Basic.lean:421–425, no injectivity clause in the opened definition) is **not** stamped either way, never ABSENT (Fig 8 :39), and never upgraded from abstract to body. The Lean theorem (V5a) stands on its own opened signature; only its 1992-paper attribution cell stays abstract-grade. |
| V6 | Tether-lean consumption: "banked (tether-lean's CryptomaniaChain.lean, the record's Run 1266; the audit [propext, Quot.sound] or cleaner)" (`CryptoChainSpec.lean`:22–25; GL-1 row 47) | `IsaiahN/tether-lean` main head `16bdc84…`, `LeanReceipts/CryptomaniaChain.lean` (§6.7); local lane copy identical modulo CRLF | **CONFIRMED-opened** for the consumption body; **NOT SEARCHED** for the audit-profile subclaim | Body opened publicly: imports the Selman module (:1), delegates the three grades (`hf.not_pEqNP`, :186–207), the equivalence (`chain_selman_iff`, :211–213), and the bounded bit-by-bit inverter with full hypotheses (`chain_bitByBitInverter`, :239–247) — matching the citation's "consumption" wording and stating the V1-bounded form correctly. Its header self-labels "RUN 1266" (:9), resolving the numbering strain as a lane-numbering collision, not a missing body. Subclaim split: the "[propext, Quot.sound] or cleaner" audit profile is **not** verified in this room — the opened body contains `#print axioms` commands (:285–301) but no results, and no build was invoked (fence). That subcell stays NOT SEARCHED pending a kernel receipt; it is never read as ABSENT and supplies no upgrade here. |

**Effect on GL-1 rows (stamps applied by the main session, not rewritten here):** rows 2–4 grade theorems (V2–V4) move from correspondence-citation provenance to body-verified provenance at the pinned rev `73c76b4…`, grade unchanged (SPEC-GRADE-HYPOTHESIS, SUPPLIED-AT-GRADE at that grade only). Row 2's `exists_polyTime_preimage_solver` parenthetical gloss (V1) and the 1992-paper attribution tag (V5b) are scope-revision triggers (§11). Row 47's cell (V6) is now opened for the consumption body; its audit subclaim remains NOT SEARCHED.

## 9. SIX-QUESTION AUDIT

1. **Where did you start, and how far have you come?** Started from the GL-2 registration with ceiling `PROVENANCE-ASSESSED-IN-OPENED-SOURCES`, GL-1 rows 2–4 + 47, and the citation at `CryptoChainSpec.lean`:14–29. Ended with the pinned rev named (`73c76b4…`, tether-lean head `16bdc84…`), five upstream signatures + consumption delegations quoted, and six stamped items (V1–V6, V5 split): 4 CONFIRMED (V2–V4, V5a), 1 MIS-CITED gloss (V1), 1 CONFIRMED-opened body with a NOT SEARCHED audit subclaim (V6), 1 NOT SEARCHED body at abstract grade (V5b). Description narrowed (every cited name now carries a checked signature or a quoted diff); reach unchanged (no premise supplied, no P/NP verdict either way, by registration).
2. **What traction held?** Tether quoted verbatim before verdicts (§4: Fig 9 :60, Fig 8 :39, Fig 2 :40, Fig 6 :21, Rules 10/11) with seven strain tests including the mandatory name-match ≠ statement-match test (§4.1); census stated before the world (§3, URLs/statuses/revs); bodies opened themselves (raw pinned fetches, public consumption body, publisher abstract). Refused terms with what refused them: "name present ⇒ CONFIRMED" (strain 1, fired at V1); "gloss = statement" (V1 diff: dropped `hbound`/`htarget`/bounded condition); "per-f theorem ⇒ premise supplied" (Rule 10, strain 2); "abstract ⇒ 1992 body" (V5b; preview-only access); "opened body ⇒ audit verified" (V6 subclaim: `#print` commands are not results, no build); "local copy + public copy = two witnesses" (Fig 2 :40, strain 4); "NOT SEARCHED ⇒ ABSENT" (Fig 8 :39, V5b/V6 subcell).
3. **What is still open, and what would close it?** (i) The V1 gloss in `CryptoChainSpec.lean`:18–19 / GL-1 row 2 parenthetical — closable by a wording restamp to the bounded form (named §11, not edited here). (ii) The 1992 body (V5b) — closable only by opening the article body (institutional/subscription route) and checking its equivalence statement + one-one definition against Basic.lean:421–425. (iii) The audit-profile subclaim (V6) — closable only by a kernel receipt (build), which this room's fence forbids and a future registration must gate. (iv) The Run-1266 numbering collision (PvNP-Lean record RUN 1266 vs tether-lean lane Run 1266, §6.7 header) — explained by the opened header; no further opening needed unless the main session wants the tether-lean record body itself.
4. **What did the aggregate surface (unbundled)?** The citation decomposes into: three grade theorems whose docstrings carry the cited existence wording verbatim (V2–V4), one iff theorem matching "equivalence" at Lean grade (V5a), one gloss stronger than its signature (V1), one bibliographic tag whose paper body is abstract-grade here (V5b), and one consumption body that delegates correctly and states the bounded inverter correctly while leaving its audit results outside the file (V6). No averaging across items was performed; the V1 diff does not propagate to V2–V4 (upstream internal uses instantiate the dropped hypotheses at Selman.lean:760 and :775, cited in V1) and the V5b abstract limit does not demote V5a (different objects: publisher page vs Lean signature).
5. **Status per item?** MUST-REMAIN-TRUE: rev hashes as pinned in §3 (formal-papers `73c76b4…` inputRev `v4.36.0`; tether-lean main head `16bdc84…` at fetch); Fig 8 :39 / Fig 9 :60 / Fig 2 :40 caps; Rules 10/11 as quoted; hypothesis grade of rows 2–4 unchanged; route ceiling; kernel arbiter not invoked. POSSIBLY TRUE: the 1992 body states the iff at a definition matching (or differing from) Basic.lean:421–425 — undecided here either way; the audit profile is `[propext, Quot.sound]` or cleaner — undecided here (no build). EXCLUDED: any unconditional-solver reading of V1; any body-grade claim about Selman 1992 from this pass; any P=NP / P!=NP claim; ABSENT readings of V5b or the V6 audit subcell.
6. **Which is a room?** None is opened by this artifact. Buildable next pieces (restamps and the two gated openings) are named with Rule 11 gates in §11 only; each needs its own registration. Re-running a fetch or re-reading an opened body would be repetition (five-failures #5).

## 10. FIVE-NAMED-FAILURES CHECK

1. **Renamed closure?** Refused: name-match is not statement-match (V1); abstract-grade is not body-grade (V5b); opened-body is not kernel-checked (V6 audit subclaim); body-verified provenance is not a supplied premise (V2–V4 at SPEC-GRADE-HYPOTHESIS); lane Run 1266 is not repo RUN 1266 (§6.7).
2. **Anchor read too narrowly?** Refused: three anchors kept apart — pin files (lakefile/manifest revs) for *which* body, raw fetched bodies for *what* the signatures say, publisher page for the 1992 article's access state. No lakefile comment ("revs identical") was accepted as a body; no `#print axioms` command was accepted as an audit result (Fig 9 :60).
3. **Inert vocabulary?** Refused: "CONFIRMED", "MIS-CITED", "NOT SEARCHED", "ABSTRACT-GRADE", "body-verified at SPEC-GRADE-HYPOTHESIS" each change a row's stamp if deleted (deleting the hypothesis grade would falsely promote V2–V4 to supplied premises; deleting ABSTRACT-GRADE would falsely promote V5b to a body check; deleting MIS-CITED would hide the V1 diff).
4. **Descriptive pricing?** Refused as verdict-pricing: no bits/actions price is computed or summed; currencies are the rows' own (rev hashes for identity, signature lines for content). Hashes/statuses in §3 are budget objects with denominators stated (bytes, line numbers, revs), never a summed verdict (Fig 9 :60).
5. **Repetition as traction?** Refused: one document-verification pass over opened bodies (§3.2); no lane rebuilt, no theorem re-derived, no GL-1 row re-stamped by citation alone. The single new object is the per-item stamp table (§8).

## 11. NEXT PIECE — inventory restamps and gated openings (named only; no room opened)

Rule 11 gates (quoted §4) applied per candidate: **(G1)** closure distinct from banked closures; **(G2)** DECIDES outcomes differ checkably (A≠B); **(G3)** fifth-failure distinctness stated; **(G4)** shadow stated before search. User decision gates only commitments outside corridor discipline — the subscription-body opening in (b) is such a commitment and is named as gated, not pre-cleared.

- **(a) GL-1 row 2 + `CryptoChainSpec.lean` gloss restamp (V1 trigger).** Restamp row 2's `exists_polyTime_preimage_solver` parenthetical from the unconditional gloss to the bounded form quoted §6.1 (poly-time `bound`/`target` hypotheses + bounded-preimage conclusion), keeping row 2's grade theorem (V2) CONFIRMED/body-verified at SPEC-GRADE-HYPOTHESIS. History is not rewritten: GL-1 row 2 and the 1390 header stay as banked; the restamp is a new scoped note. G1 distinct (wording/provenance closure vs inventory closure); G2 outcomes differ (bounded restamp lands / bounded form refused at a cell); G3 distinct (no V1 fetch re-run); G4 shadow: letting the bounded restamp silently strengthen the average-grade row, or editing the banked header in place. **Buildable next as a document restamp, registration required.**
- **(b) Selman 1992 body opening (V5b cell).** Open the article body (DOI `10.1007/BF01374525`, subscription/institutional route) and check its equivalence statement and one-one/honest definition against Basic.lean:421–425. G1 distinct (publisher-article closure vs Lean-body closure); G2 outcomes differ (definition-match / definition-delta quoted / body still unreachable → stays NOT SEARCHED); G3 distinct (abstract already opened; body is the new object); G4 shadow: upgrading abstract-grade to body-grade, or reading a definition delta as refuting the Lean theorem (different objects). **Gated by the access commitment; registration required, not pre-cleared.**
- **(c) GL-1 row 47 audit-subclaim receipt (V6 subcell).** A kernel-side build of `CryptomaniaChain.lean` at tether-lean head `16bdc84…` (or a pinned rev) harvesting the `#print axioms` (:285–301) results for the three `not_pEqNP` theorems + `selman_exists_worstCaseOneWay_iff_not_pEqNP`. G1 distinct (kernel-receipt closure vs document-verification closure — this room's closure is spent); G2 outcomes differ (profile `[propext, Quot.sound]` or cleaner confirmed / choice or delta named / NOT BUILT with obstacle); G3 distinct (no body re-read as traction); G4 shadow: presenting a build receipt as a premise supply (Rule 10 strain §4.2). **Buildable next only under a build registration with lane discipline; not opened here.**
- **No other restamp:** V2–V4 upgrade GL-1 rows 2–4 provenance to body-verified (main-session stamp action, §8 effect note); V5a needs no inventory change beyond the V5b attribution tag split in (b).

## 12. SOURCES GRADED

| Grade | Source (as opened) | Used for |
|---|---|---|
| PRIMARY-BODY (pinned upstream) | formal-papers raw at `73c76b4…`: `Selman.lean`, `Basic.lean`, `PvsNP.lean` (§3.2; hashes there) | V1–V5a signatures, grade predicates, `PEqNP` definition |
| PRIMARY-BODY (consumption, public) | `IsaiahN/tether-lean` main head `16bdc84…`: `LeanReceipts/CryptomaniaChain.lean` + lake pins | V6 import/delegation lines; bounded-inverter statement |
| ABSTRACT-GRADE | Springer page DOI `10.1007/BF01374525` (abstract opened; body preview-only) | V5b bibliographic identity + abstract definition; body NOT SEARCHED |
| LANE-PIN (local) | `PvNP-Lean/lean/lakefile.toml`, `lake-manifest.json`, `lean-toolchain`; `decode/LeanReceipts` lake pins | pinned rev `73c76b4…` / inputRev `v4.36.0` |
| LOCAL-IDENTICAL-COPY (one pool) | materialized `.lake/packages/FormalPapers/.../Selman.lean`; local `LeanReceipts/CryptomaniaChain.lean` | CRLF-normalized identity check vs public bodies; never a second witness |
| CORRIDOR-CITATION (under test) | `CryptoChainSpec.lean`:14–29, :101–108; GL-1 rows 2–4, 47; ROOM GL-2 registration | the wording stamped in §8; not evidence for itself |
| SEARCH-RESULT (listing only) | DBLP / Semantic Scholar records for Selman 1992 | title/venue/pages corroboration; no body weight |

Scratch evidence (outside repo): `C:/Users/Admin/Documents/PvNP-thread/gl2/` — `Selman.lean`, `Basic.lean`, `PvsNP.lean`, `CryptomaniaChain_public.lean`, `tether_lakefile.toml`, `tether_lake-manifest.json`, `tether-lean_main_commit.json`, `census_log.txt`. Nothing was vendored into the repo; no `.lean` file in either lane was touched; no build was run.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO P=NP / P!=NP CLAIM; NO PREMISE SUPPLIED (HYPOTHESIS GRADE UNCHANGED). TWO GRADES NEVER MERGED. NOT FOUND / NOT SEARCHED NEVER ABSENT (Fig 8 :39). KERNEL ARBITER NOT INVOKED (DOCUMENT VERIFICATION ONLY, NO BUILD).
