# ROOM BU — Euler binary / Jacobi symbol: two ancestors of existing seats (bounded source-read)

Status: REGISTERED / OPEN / UNBANKED. Artifact: `papers/room_bu_euler_jacobi_seats.md`. No record append, no commit, no kernel build. Scratch (primaries, extracted text) under `C:/Users/Admin/Documents/PvNP-thread/` only.

---

## 1. FIVE-LINE HEADER (verbatim from `papers/room_registrations.md`, ROOM BU)

- **DECIDES:** WATSON bounded source-read on the user's explicit 'can you look into' two historical claims: (1) Euler used binary notation in correspondence/notebooks, converted π to binary, and proved uniqueness of binary representation of integers - a precursor to representation used in circuits, NOT to circuit lower bounds; (2) Jacobi generalized the Legendre symbol to the Jacobi symbol, used in primality testing (Solovay-Strassen), a per-instance check (given n, test primality), NOT a universal lower bound over a complexity class. Task: open primaries at body grade via direct HTTP + pypdf with author/venue/year + verbatim quotes - Euler's binary uniqueness proof (the product ∏(1+x^{2^k}) = ∑x^n argument, Dunham p166; Euleriana 2023 on his 1779 BBP-type π formulas), Jacobi symbol 1837 (generalization of Legendre via quadratic reciprocity), Solovay-Strassen 1977 (SIAM J. Comput. 6:84-85). For each, classify against the atom: is it a REPRESENTATION (bits/carrier) or a PER-INSTANCE CHECK (verification of a claimed certificate) or a UNIVERSAL LOWER BOUND (slot ii)? The honest ceiling, DECLARED BEFORE searching: both are almost certainly ancestors of the representation and per-instance-check seats, i.e. Fig 9 :60 filters / Fig 10 :42 checkers, NOT slot (ii) - so the expected close is a classification (ancestor-of-a-seat, not the atom) with NOT FOUND never ABSENT, never an absence claim. If, contrary to the ceiling, a source supplies a universal property over all PPT with an exhibited violator and non-producing check -> NAME a lead with field coverage + kernel-build gap. A = B -> do not run it.
- **HOURS:** one bounded source pass; primaries at body grade; fetch failures NOT SEARCHED never ABSENT.
- **PRIOR CASE:** Run 1493 TwoCurrencies [the representation/price seat], Runs 1445/1480 acceptance layer [per-instance checks as a seat], Room BA 1574 [non-producing verifier seat], Run 1515 [checker/representation as seats, not bridges], Fig 9 :60, Fig 10 :42, Fig 6 :21, route ceiling.
- **ANALOGUE:** locating two ancestors in the lineage of existing seats - a family tree exercise, not a new instrument [actors / currency / anchor = the historical result / the seat it anticipates / slot (ii)].
- **LIMIT:** no P!=NP claim, no circuit lower bound (route ceiling), no collapse proof, two grades never merged (a per-instance check is NOT a universal over a class); a lead is a named import with kernel-build gap, NOT a receipt; no kernel build; scratch under C:/Users/Admin/Documents/PvNP-thread/ only.

---

## 2. DECLARED CEILING (stated before search, held throughout)

Declared verbatim in DECIDES and held unchanged: **both objects are almost certainly ancestors of the representation and per-instance-check seats — Fig 9 :60 filters / Fig 10 :42 checkers — NOT slot (ii).** The expected close is therefore a **classification (ancestor-of-a-seat, not the atom)**, with every failed fetch marked **NOT FOUND / NOT SEARCHED, never ABSENT**, and with **no absence claim** anywhere in this artifact.

Corridor ceilings carried from the registration and `OWF_WORKING_METHOD.md`: no circuit lower bound attempted or banked (route ceiling); no P=NP or P≠NP claim; no collapse proof; two grades never merged (a per-instance check is not a universal over a class); a lead would be a named import with a kernel-build gap, not a receipt; the kernel is the arbiter. The atom — SHAPE(Q,f)'s one unfilled slot (ii), the proved universal over PPT with its witness-side twin (iii) and the non-producing check (viii) (`the_answer_shape_bound.md`, Run 1494) — stays **OWED**.

---

## 3. QUESTION

Two historical claims, each to be classified into **exactly one** seat:

- **Claim E (Euler).** Euler used binary notation, converted π to binary, and proved uniqueness of binary representation of integers. Is this a precursor to **representation** (bits/carrier — Fig 9 :60 filter), or does it reach a **universal lower bound** (slot ii)?
- **Claim J (Jacobi / Solovay–Strassen).** Jacobi generalized the Legendre symbol via quadratic reciprocity; the symbol is used in primality testing (Solovay–Strassen). Is this a **per-instance check** (verification of a claimed certificate — Fig 10 :42 checker), a representation/filter, or a **universal lower bound** (slot ii)?

For each: apply the eight slots of `SHAPE(Q,f)` (Run 1494) and the five-attribute filter PASS-1..5 (Run 1566). Per object, never averaged (Fig 1 :19/:22).

---

## 4. DOMAIN CENSUS (per claim, before any verdict)

The seat inventory being classified against — fixed before search, from the prior-case rows:

| seat | what it holds | banked row |
|---|---|---|
| REPRESENTATION (bits/carrier) | bits as a description currency; the two-currency theorem (no faithful scalarization of bits and actions) | Run 1493 `TwoCurrencies`; Fig 12 :125-130 |
| PER-INSTANCE CHECK (checker) | a per-instance acceptance/kill check; a verifier that checks a supplied certificate and does not author it | Runs 1445/1480 acceptance layer; Room BA 1574 `VerifierSeatToy` (OLEAN 7F21EF1D373BCCB7, TOY grade); Run 1515 checker-as-seat-not-bridge |
| UNIVERSAL LOWER BOUND (slot ii) | a proved universal Q over all PPT, violated by an exhibited f, checked by a verifier that cannot produce Q | Run 1494 — the one unfilled slot; no row supplies it |

**Census of Claim E's quantities.** (a) A representation of integers as sums of powers of 2; (b) existence **and uniqueness** of that representation, proved by the infinite-product identity ∏(1+x^{2^k}) = 1 + x + x² + … = 1/(1−x); (c) two BBP-type series for π whose terms "proceed only by powers of two", enabling extraction of the m-th binary digit of a **fixed constant** without earlier digits. Every one of these is a statement about a **carrier** (bits, digits, numeral representation) or a **computation on a fixed instance** (π). None is a predicate of *algorithms*; none ranges over a complexity class; none exhibits a PPT violator; none has a non-producing verifier of a universal claim. **Domain: representation.** The uniqueness proof is a *filter on representations* (which sums are admissible), not a verdict about any class (Fig 9 :60), and Dunham himself notes the result "long predated Euler" — the novelty is the route (infinite products), not a new object.

**Census of Claim J's quantities.** (a) The Jacobi symbol (a/n) = ∏(a/pᵢ)^{αᵢ} over the prime factorization of odd n, a product of Legendre symbols, obeying quadratic reciprocity; (b) an O(log a log b)-style computation of that symbol for a **given** pair (a, n); (c) Solovay–Strassen: for an **odd integer n supplied as input**, draw random a, compare ε ≡ a^{(n−1)/2} mod n with δ = (a/n), and output "prime" or "composite". The output is a **per-instance verdict** about the supplied n, certified/attested by a supplied witness a; the checker computes modular exponentiation and a Jacobi symbol and does not author the primality of n. **Domain: per-instance check**, with the Jacobi-symbol computation itself a cheap representation/filter instrument (Fig 9 :60). No theorem here ranges over all PPT algorithms, exhibits a class violator, or yields a lower bound.

**Strain test (Fig 9 :60).** "Use filters for the budget and witnesses for the verdict." The uniqueness identity and the Jacobi computation are *filters* (admissibility of a representation; cheap computation of a symbol). Solovay–Strassen uses a witness a for a *per-instance* verdict about n — but the verdict is about that n, not about a universal Q over a class, so it cannot be promoted to slot (ii) without a grade merge (forbidden). The domains are correct; no re-census is forced.

---

## 5. TETHER — figures quoted verbatim BEFORE any verdict

- **Fig 9 :60:** "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
- **Fig 10 :42:** "A verifier that can reconstruct the claim cannot verify it." (and :43: "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."; :84 names zero-knowledge as the see-also seat)
- **Fig 6 :21:** "MINT composes inside the closure and can never add an atom." (:23: "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs.")
- **Fig 8 :39:** "So a search that finds nothing is never a proof of absence."

**Strain tests on the governing lines.** Fig 9 :60 governs the filter/verdict distinction and so decides Claim E (uniqueness identity = filter) and the Jacobi-computation half of Claim J; it does not license reading a per-instance verdict as a class verdict. Fig 10 :42 governs a checker of a claimed certificate: Solovay–Strassen's modular check fits the *shape* of a non-producing checker (it uses a, does not manufacture n's primality), but Fig 10's seat is a checker *of a universal claim* at the ground-maintainer grade; this object checks one n. Fig 6 :21 governs mint vs import: both historical results are ancestors already *inside* the seat closures — a representation atom and a checker atom — so re-deriving them cannot add slot (ii)'s atom. Fig 8 :39 governs my own failed fetches: a 403/404/Cloudflare block is NOT SEARCHED and yields no absence conclusion. Correct quantities throughout; verdicts follow.

---

## 6. WORLD — opened primaries, body grade, with author / venue / year and verbatim quotes

All opened under the corridor's body-grade discipline (direct HTTP + pypdf 7.1.1; browse tool where webfetch failed). Failed fetches are marked NOT SEARCHED; none is treated as ABSENT.

### 6.1 Claim E — Euler binary uniqueness (Dunham)

**Primary (body grade).** William Dunham, *Euler: The Master of Us All*, Mathematical Association of America, 1999, Chapter 8 "Euler and Combinatorics", **pp. 166–167**. Opened via Internet Archive full-text OCR (`euler-the-master-of-us-all-dunham`, HTTP 200, 354,493 bytes `dunham_djvu.txt`; page header in the text reads "166 Euler: The Master of Us All"). OCR of the displayed math is degraded; the prose below is verbatim from the opened text.

> "Euler introduced the infinite product P(x) = (1+x)(1+x²)(1+x⁴)(1+x⁸)…, 'in which each exponent is the double of its predecessor.' Reasoning as before, Euler knew that, upon expanding this product, he would get as many xⁿ terms as there were ways (if any) of writing n as the sum of powers of 2."

> "Since each whole number occurs exactly once as an exponent in the series… it follows that every whole number can be expressed as the sum of terms in the geometric progression … 1, 2, 4, 8, 16, 32, … and this sum is *unique* [italics added]." — "He had thereby established the unique binary representation of each integer."

> "Worth noting here is not so much the final result, which long predated Euler. Rather, it is the unusual route by which he obtained it: employing the infinite products that had proved so useful in his analysis of partitions."

Dunham's own source pointer (opened only via Dunham, not at body grade here): "Chapter XVI of Book I of his *Introductio* contains a thorough development of these ideas." **Euler's original *Introductio* passage — NOT SEARCHED at body grade (not opened), never ABSENT.**

### 6.2 Claim E — Euler's 1779 BBP-type π formulas (Craig-Wood)

**Primary (body grade).** Nick Craig-Wood, "Euler Found the First Binary Digit Extraction Formula for π in 1779," *Euleriana* **3(1) (2023): 23–30**, article 3, DOI 10.56031/2693-9908.1049 (author/venue/year/pages confirmed by the journal's own cover page and by Wikipedia's BBP reference list). Opened via Scholarly Commons PDF (9 pages, 369,033 bytes, HTTP 200 after browser-session cookie; `craig_wood.pdf` → `craig_wood.txt`).

> "In 1779 Euler discovered two formulas for π which can be used to calculate any binary digit of π without calculating the previous digits. Up until now it was believed that the first formula with the correct properties (known as a BBP-type formula) for this calculation was published by Bailey, Borwein and Plouffe in 1997." (Abstract, p. 23)

> "Euler noted about equation (3), 'This occurs as most noteworthy, because all these series proceed only by powers of two' and it is indeed this property which enables its use as a binary digit extraction formula for π. Euler did not make the leap to note that this formula could be used for binary digit extraction — that was Bailey, Borwein and Plouffe's stroke of genius — but amazingly he did find two formulas of the right form 200 years earlier." (§6 Conclusion, p. 29)

> "This formula calculates 30 bits of π per iteration or about 9 decimal places." (§3, p. 26)

Euler's original, as cited by Craig-Wood: "Euler's 1779 paper 'De novo genere serierum rationalium et valde convergentium quibus ratio peripheriae ad diametrum exprimi potest' [5] (E706)" — *Nova acta academiae scientiarum Petropolitanae* 11 (1793), 1798, pp. 150–154, 169; reprinted *Opera Omnia* I.16, pp. 21–27; English translation by Jordan Bell. **E706 original and Bell translation — NOT SEARCHED at body grade (not opened), never ABSENT.**

### 6.3 Claim J — Jacobi symbol 1837

**Opened encyclopedia article (body grade).** Wikipedia, "Jacobi symbol" (rendered 2026-11-28; full body fetched). It cites the primary as Jacobi, C. G. J. (1837), "Über die Kreisteilung und ihre Anwendung auf die Zahlentheorie," *Bericht Ak. Wiss. Berlin*, 127–136.

> "The Jacobi symbol is a generalization of the Legendre symbol. Introduced by Jacobi in 1837, it is of theoretical interest in modular arithmetic and other branches of number theory, but its main use is in computational number theory, especially primality testing and integer factorization; these in turn are important in cryptography."

> "For any integer a and any positive odd integer n, the Jacobi symbol (a/n) is defined as the product of the Legendre symbols corresponding to the prime factors of n." — "If n is (an odd) prime, then the Jacobi symbol (a/n) is equal to (and written the same as) the corresponding Legendre symbol."

> "The above formulas lead to an efficient O(log a log b) algorithm for calculating the Jacobi symbol, analogous to the Euclidean algorithm for finding the gcd of two numbers."

> "So if it is unknown whether a number n is prime or composite, we can pick a random number a, calculate the Jacobi symbol (a/n) and compare it with Euler's formula; if they differ modulo n, then n is composite; if they have the same residue modulo n for many different values of a, then n is 'probably prime'. This is the basis for the probabilistic Solovay–Strassen primality test and refinements such as the Miller-Rabin and Baillie–PSW primality tests."

**Webfetch/HTTP failures — NOT SEARCHED, never ABSENT:** `encyclopediaofmath.org/wiki/Jacobi_symbol` returned a webfetch transport error, then HTTP 404 / self-signed-cert failure on direct attempt. The named Jacobi 1837 *Bericht* paper body was not opened. Neither failure is an absence claim. The encyclopedia reading corroborates the generalization-via-quadratic-reciprocity and per-instance-computation picture; it is not a transfer bridge (Run 1515).

### 6.4 Claim J — Solovay–Strassen 1977

**Provenance + abstract primary (body grade).** Crossref DOI record for **10.1137/0206006** (HTTP 200 via webfetch): R. Solovay and V. Strassen, "A Fast Monte-Carlo Test for Primality," *SIAM Journal on Computing*, vol. 6, no. 1, pp. **84–85**, published print **March 1977**, publisher SIAM. Verbatim deposited abstract (the apparent `ε = 6` is a deposit typo for `ε = δ`, reported as a provenance fact, not silently corrected):

> "Let n be an odd integer. Take a random number a from a uniform distribution on the set {1, 2, ⋯, n −1}. If a and n are relatively prime, compute the residue ε ≡ a^{(n − 1)/2} (mod n) … and the Jacobi symbol δ = (a /n). If ε = 6, decide that n is prime. If either gcd (a,n) > 1 or ε ≠ δ decide that n is composite. Obviously, if n is prime, the decision made will be correct. We will show below, that for composite n the probability of an incorrect decision is ≦ 1 / 2. The number of multiprecision operations needed for the whole procedure is < 6 log₂ n. m-fold repetition using independent random numbers yields a Monte-Carlo test for primality with error probabilities 0 (if n is prime) and < 2^{-m} (if n is composite) and with multiprecision arithmetic cost < 6m log₂ n."

**Full SIAM PDF — NOT SEARCHED, never ABSENT:** `epubs.siam.org/doi/pdf/10.1137/0206006` returned HTTP 403 (Cloudflare challenge / full-access restriction) via direct HTTP and via the browse tool; the abstract page likewise 403 to webfetch. The Crossref abstract and bibliographic record are the opened primary-grade evidence; the full 2-page body was not opened.

**Secondary body (corroboration only, never flips a figure verdict).** Keith Conrad, "The Solovay–Strassen Test," UConn undergraduate number-theory blurbs, 11 pages (HTTP 200, 286,620 bytes, `conrad_solovaystrassen.pdf`). Verbatim: Definition 2.1 "an integer a ∈ {1, …, n − 1} … is called an **Euler witness for n**"; Theorem 3.1 (Solovay–Strassen) "Let n be an odd composite positive integer. There is an integer a in {1, . . . , n − 1} such that (a, n) = 1 and a^{(n−1)/2} ≢ (a/n) mod n." This is a per-instance certificate/witness for the supplied n — the checker uses a and does not author n's primality.

---

## 7. VERDICT per claim, with reversers

**Verdict E — ANCESTOR-OF-THE-REPRESENTATION-SEAT. Classified; NOT the atom; NOT slot (ii).** Euler's product identity is a uniqueness theorem for a numeral *carrier* (a filter on which sums count, Fig 9 :60), and the 1779 π-series are digit-extraction formulas for a fixed constant (bits/carrier, with a cheap per-digit computation). Both are ancestors of the representation seat (Runs 1493/1515). No universal Q over PPT, no exhibited class violator, no non-producing check of a universal claim. The ceiling held; expected close obtained. Reversers (imports, not banked): **R-E1** a source in which the uniqueness identity is stated as a proved universal predicate over all PPT algorithms with an exhibited violation and a non-producing verifier; **R-E2** a source deriving any complexity-class statement from the binary-uniqueness or BBP results. None opened; NOT FOUND, never ABSENT.

**Verdict J — ANCESTOR-OF-THE-PER-INSTANCE-CHECK-SEAT (with a representation/filter face for the Jacobi symbol). Classified; NOT the atom; NOT slot (ii).** Jacobi's generalization is an algebraic/carrier tool; its computation and Solovay–Strassen's ε-vs-δ comparison are cheap checks of a supplied witness a for a **given** n — the per-instance-check seat (Runs 1445/1480; Room BA 1574; Fig 10 :42 shape). The test's own guarantee is a per-n error bound (≤ 1/2, reduced by m-fold repetition), not a universal lower bound over a complexity class. The ceiling held; expected close obtained. Reversers (imports, not banked): **R-J1** a source supplying a proved universal property over all PPT (with exhibited violator and non-producing check) from the Jacobi/Solovay–Strassen mechanism; **R-J2** any unconditional complexity-class lower bound derived from it (which would in any case meet the route ceiling and is not attempted). None opened; NOT FOUND, never ABSENT.

No source supplied the contrary-to-ceiling conjunction (universal property over all PPT + exhibited violator + non-producing check), so **no lead is named** and no kernel-build gap is priced.

---

## 8. SEAT-CLASSIFICATION TABLE — eight slots + five-attribute filter, per object

`SHAPE(Q,f)` eight slots (Run 1494): (i) statable without naming the class; (ii) universal AND proved; (iii) violated by exhibited f; (iv) non-natural; (v) non-relativizing; (vi) action currency; (vii) record boundary; (viii) non-producing check. Five-attribute filter (Run 1566): PASS-1 not a min/expensive object; PASS-2 per-object not bulk; PASS-3 proved premise not unfilled reduction; PASS-4 general-grade by construction not toy merge; PASS-5 terminates at OWF/P≠NP not derandomization/wrong terminus.

| object | seat (exactly one) | (i) | (ii) | (iii) | (iv)–(v) gates | (vi)–(vii) | (viii) | five-attribute filter | slot (ii)? |
|---|---|---|---|---|---|---|---|---|---|
| Euler binary uniqueness (product identity, Dunham p166) | **REPRESENTATION** | PASS as statement about integers, not about algorithms | **FAIL** — universal over integers' representations, not a proved ∀ over PPT | **FAIL** — no algorithm f exhibited | n/a (no complexity-class claim) | FAIL — bits/carrier, not action or record-boundary currency | n/a (no universal check) | PASS-1/2/3 (cheap, per-n, proved); PASS-4 n/a (not a complexity object); **PASS-5 FAIL — terminus is representation uniqueness, not OWF/P≠NP** | **No** |
| Euler 1779 BBP-type π formulas (Craig-Wood, Euleriana 2023) | **REPRESENTATION** | PASS (binary digit extraction for a fixed constant) | **FAIL** — no ∀ over PPT | **FAIL** — no f | n/a | FAIL — bits/digits, per-digit computation | n/a | PASS-1/2/3; PASS-4 n/a; **PASS-5 FAIL — terminus is π's digits** | **No** |
| Jacobi symbol (generalization of Legendre, 1837) | **REPRESENTATION / filter** (carrier-side instrument for the check) | PASS (product of Legendre symbols) | **FAIL** — algebraic identity, not ∀ over algorithms | **FAIL** | n/a | FAIL — multiplicative symbol computation, not actions/record | n/a | PASS-1/2/3; PASS-4 n/a; **PASS-5 FAIL — terminus is symbol computation** | **No** |
| Solovay–Strassen test (SIAM J. Comput. 6:84-85, 1977) | **PER-INSTANCE CHECK** | PASS (statable per n) | **FAIL** — ∀ is only over random a for one n, not over PPT | **FAIL** — witness a is not a class violator | n/a | FAIL — multiprecision cost < 6 log₂ n is computation cost, not finding-out cost over a class | PASS in *shape* (checker uses a, does not author n's primality) but at **per-instance grade**, not the universal-proof check of slot (viii) | PASS-1/2/3 (cheap, per-n, proved error bound); PASS-4 n/a; **PASS-5 FAIL — terminus is primality of n** | **No** |

Reading: every object passes the trivially-statable/proved/cheap attributes but fails at slot (ii) and at **PASS-5 (wrong terminus)** — the same first-hop failure the five-attribute filter predicted (Runs 1566/1567). The two grades are never merged: a per-instance checker is not a universal check over PPT (Fig 9 :60, Fig 10 :42). Neither object is the atom; no row supplies slot (ii).

---

## 9. BETWEEN-LOOP AUDIT (six questions)

1. **Start → end.** Started at two historical claims with a declared ceiling; ended at two seat classifications (representation; per-instance check) plus a filter-verified kill-map. Residual unchanged in kind (the atom stays OWED); the new information is that two named ancestors are now *located and typed*, not that reach moved.
2. **Traction.** Four primaries opened at body grade with author/venue/year and verbatim quotes (Dunham 1999 pp.166–167; Craig-Wood 2023 pp.23–29; Wikipedia/Jacobi 1837 article; Crossref/Solovay–Strassen 1977 + Conrad body), four figure lines quoted verbatim before any verdict, strain tests run, eight slots and PASS-1..5 applied per object. Classification traction only — no atom, no receipt, as LIMIT requires.
3. **Open.** The atom (slot ii/iii/viii); the unopened bodies (Euler *Introductio* Ch. XVI, E706 + Bell translation, Jacobi 1837 *Bericht*, the full SIAM 2-page PDF) marked NOT SEARCHED; reversers R-E1/R-E2/R-J1/R-J2.
4. **Aggregate (unbundled).** Representation ≠ class predicate; uniqueness over integers ≠ universality over PPT; binary digit of π ≠ witness against an algorithm; Jacobi symbol (carrier) ≠ primality verdict; per-instance n-check ≠ universal Q; cheap O(log) check ≠ non-producing check of a universal claim; proved error bound ≠ proved universal lower bound; body-grade primary ≠ grade of a complexity theorem; NOT FOUND ≠ ABSENT. None summed into "history is irrelevant."
5. **Statuses.** Must-remain-true: the declared ceiling, the four figure lines, the eight-slot residual (Run 1494), the five-attribute filter (Run 1566), the two-grade rule, the route ceiling. Possibly true: the unopened bodies would further confirm the classifications (they would not move a verdict); a contrary-to-ceiling source named in a reverser. Excluded: slot (ii) reached; any absence claim; a circuit lower bound; a kernel build here.
6. **Rooms.** None new. Re-opening spent closures (Runs 1493/1515/1445/1480/1574) would be repetition (failure #5). The historical line is classified and spent; no OUTWARD room is chartered on it without a new closure. A future source matching a reverser would be scored against the eight slots before any loop.

---

## 10. FIVE-NAMED-FAILURES CHECK

1. **Renamed closure** — refused: no banked closure was re-run; two historical objects were read and typed against fixed seats. A = B did not arise.
2. **Anchor read too narrowly** — refused: each verdict is anchored to the opened primary's verbatim quote and a specific figure line, not to an impression of "Euler" or "Jacobi." OCR-degraded math was flagged, not silently smoothed.
3. **Inert vocabulary** — refused: "ancestor," "seat," "filter," "checker," "per-instance" each change a disposition; no object was labelled "ancestor" without a named failing slot (ii) and failing PASS-5, and no failed fetch was called ABSENT.
4. **Descriptive pricing** — refused: the two claims and their four primaries were scored per object; no averaging into "the historical results fail." The Crossref `ε = 6` deposit typo is reported as provenance, not corrected away.
5. **Repetition as traction** — refused: no record append, no commit, no kernel build; scratch stayed under `C:/Users/Admin/Documents/PvNP-thread/`. Failed fetches (Encyclopedia of Mathematics, full SIAM PDF, E706, Jacobi 1837 body) are NOT SEARCHED, never used as absence.

---

## 11. NEXT PIECE

The two claims are classified and the historical line is closed as **ancestor-of-a-seat, NOT the atom**: Euler's binary uniqueness and π digit-extraction formulas sit in the **representation** seat; Jacobi's symbol and Solovay–Strassen sit in the **per-instance-check** seat (with the symbol itself a carrier/filter). No lead, no grade, no receipt is produced. The atom stays **OWED**.

The only piece that would reopen this line is a source matching a reverser (R-E1/R-E2/R-J1/R-J2): a proved universal property over all PPT, violated by an exhibited f, checked by a verifier that cannot produce Q. Should one appear, **NAME it as a lead with field coverage, the source quote (author/venue/year), and the kernel-build gap — NOT a receipt**; do not build it here. The unopened bodies are NOT SEARCHED and may be opened as provenance confirmation, but cannot move a classification already decided by the figures. No circuit lower bound is attempted or banked (route ceiling); the two grades stay unmerged; the kernel is the arbiter.

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO P=NP OR P≠NP CLAIM. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO COLLAPSE PROOF. TWO GRADES NEVER MERGED (A PER-INSTANCE CHECK IS NOT A UNIVERSAL OVER A CLASS). NOT FOUND / NOT SEARCHED NEVER ABSENT. THE KERNEL IS THE ARBITER.
