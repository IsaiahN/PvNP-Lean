# Loop williams_sources_02: round-2 bibliography verified item by item (text pages only)

DECIDES: for each of the 7 round-2 user-supplied items, whether a text
page was actually opened and what it returned, or whether the item is
EXISTS-NOT-OPENED / NOT-FOUND under named searches; plus the bridge-use
mapping (Tier A primary citation, B3c frontier status, B4 equivalence
intuition sources).
HOURS: one verification pass over HTML landing pages and search results;
no PDF URL was fetched in this pass.
PRIOR CASE: loop_williams_sources_01 (12 round-1 items verified),
loop_bridgeequiv_02 (B4 discharge progress), PvNP-Lean HEAD 1e4aa6e6
(verified by `git log --oneline -8` at pass start: "1e4aa6e6 loop_15:
Stage2Vanish general iff ...").
ANALOGUE: n/a (bibliographic verification; no analogue is used as
evidence).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound claim.
Nothing below proves any external theorem; external statements are
cited only in the exact form opened, or labelled search-only.

QUESTION (effect terms): round 2 supplies a DOI, a Weizmann "choices"
page, two PDFs, a Simons boot-camp page, a YouTube talk, and two book
parts. Effect if used unverified: a PDF title could be cited for
contents never opened, and a landed-on JS/maintenance page could be
quoted as if it were the paper. This pass therefore opens HTML text
pages only, records every fetch failure verbatim, and downgrades every
unopened PDF to EXISTS-NOT-OPENED with search-only evidence labelled.

DOMAIN CENSUS (actors: the 7 supplied items; currencies: opened text
only, unsummed verdicts):
- Verdict vocabulary: VERIFIED-OPENED (text page opened, exact quote
  returned), EXISTS-NOT-OPENED (existence from a search index or a
  directory listing only; contents not cited), NOT-FOUND (named
  searches tried, never ABSENT), ID-CORRECTED (supplied URL/identifier
  replaced by the one the opened or indexed text actually shows).
- Retry context: loop_williams_sources_02 first attempt
  (ses_d62712e56ffeAajcbmkqBu0qs8) died on "No endpoints found that
  support file input" (PDF fetch endpoint failure); no file landed.
  This pass is the retry under the text-pages-only rule.
- PDF rule applied throughout: no webfetch on any PDF URL. A PDF is
  EXISTS-NOT-OPENED unless a text-layer fetch genuinely returns text;
  none did here because none was attempted.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies the round-2 list as a description
to be improved by opening, not by trusting. Fig 8 :40-42 separates the
two failure kinds found here: the three fetch failures on HTML landing
pages (ACM, wisdom.weizmann.ac.il, press.princeton.edu) are
unreachable-at-this-budget facts (remedy: more search / alternate text
pages, which this pass used), while no verdict below needs a new atom.
Fig 5 :65-66 licenses binding each returned quote as an ordinary term
in the verdict table, so the preference for corrected identifiers is
refusable by the same opening test as everything else.

## WORLD (per-source verdicts, only text actually returned this pass)

| # | Item (supplied) | Verdict | Text actually returned / failure verbatim |
|---|---|---|---|
| 1 | Williams STOC 2014, DOI 10.1145/2591796.2591858 | VERIFIED-OPENED (DOI resolver citation + arXiv abs); ACM landing itself NOT-OPENED | See item 1 below |
| 2 | Cohen/Goldreich "A taste of Circuit Complexity Pivoted at NEXP not in ACC0", wisdom.weizmann.ac.il/~oded/MC/137.html | EXISTS-NOT-OPENED (supplied page); VERIFIED-OPENED (author teaching page); ID-CORRECTED (title form, attribution) | See item 2 |
| 3 | Limaye "NEXP is not contained in ACC0", tifr.res.in/~prahladh/mysore2011/limaye-W_NEXP_ACC0.pdf | EXISTS-NOT-OPENED (PDF not fetched, per rule); ID-CORRECTED (host in search index) | See item 3 |
| 4 | Tell Toronto 2025 lecture 11 "Lower bounds for TC0" | EXISTS-NOT-OPENED (contents/title); VERIFIED-OPENED (directory listing proves file exists) | See item 4 |
| 5 | Simons boot camp page | VERIFIED-OPENED | See item 5 |
| 6 | Williams "A Dogged Pursuit For Satisfaction" UW 2024, youtu.be/qQZL-gYG7pk | VERIFIED-OPENED (oEmbed metadata only); watch-page fetch returned no title | See item 6 |
| 7a | Jukna Boolean Function Complexity Part IV | VERIFIED-OPENED (Springer landing scope); part numeral ID-CORRECTED as rendered | See item 7 |
| 7b | Wigderson Mathematics and Computation Ch.5 | EXISTS-NOT-OPENED (publisher landing fetch failed x2); Ch.5 scope search-only; DOI chapter landing VERIFIED-OPENED (thin) | See item 7 |

### Item 1. Williams STOC 2014 DOI

- VERIFIED-OPENED via DOI resolver fetch of
  https://doi.org/10.1145/2591796.2591858, which returned exactly:
  "Williams, R. (2014). New algorithms and lower bounds for circuits
  with linear threshold gates. Proceedings of the Forty-Sixth Annual
  ACM Symposium on Theory of Computing, 194–202.
  https://doi.org/10.1145/2591796.2591858"
- ACM landing itself NOT-OPENED: fetch of
  https://dl.acm.org/doi/10.1145/2591796.2591858 failed verbatim with
  {"error":{"type":"unknown","message":"Unable to fetch
  https://dl.acm.org/doi/10.1145/2591796.2591858"},"content":[]}.
  No abstract text from ACM is quoted anywhere below.
- VERIFIED-OPENED companion text page https://arxiv.org/abs/1401.2444:
  "Title: New algorithms and lower bounds for circuits with linear
  threshold gates", "Authors: Ryan Williams", "[Submitted on 10 Jan
  2014]"; abstract lines returned: "Let ACC ∘ THR be the class of
  constant-depth circuits comprised of AND, OR, and MODm gates (for
  some constant m > 1), with a bottom layer of gates computing
  arbitrary linear threshold functions."; "NEXP does not have
  quasi-polynomial size ACC ∘ THR circuits, nor does NEXP have
  quasi-polynomial size ACC ∘ SYM circuits."; "We also present an
  algorithm for evaluating depth-two linear threshold circuits (a.k.a.,
  THR ∘ THR) with exponential weights and 2n/24 size on all 2^n input
  assignments, running in 2^n · poly(n) time. This is evidence that
  non-uniform lower bounds for THR ∘ THR are within reach."
- The DOI supplied is therefore correct for this paper (resolver
  citation matches title/author/venue/pages). Search-only corroboration
  (labelled, not used as opened text): exact-title search returned the
  Theory of Computing journal version record "Title : New Algorithms
  and Lower Bounds for Circuits With Linear Threshold Gates / Authors :
  R. Ryan Williams / Volume : 14 / Number : 17 / Pages : 1-25".

### Item 2. Cohen / Goldreich "A taste of Circuit Complexity Pivoted at NEXP not in ACC0"

- Supplied page EXISTS-NOT-OPENED: fetch of
  https://wisdom.weizmann.ac.il/~oded/MC/137.html failed verbatim with
  "Unable to fetch https://wisdom.weizmann.ac.il/~oded/MC/137.html";
  the http:// retry failed the same way ("Unable to fetch
  http://wisdom.weizmann.ac.il/~oded/MC/137.html"). No text from that
  page is quoted below.
- VERIFIED-OPENED author page https://gilcohen.org/teaching returned:
  "A Taste of Circuit Complexity Pivoted at NEXP not in ACC (and more)"
  followed by "Weizmann Institute of Science 2012/3", with links
  "[course blog](http://lowerbounds.wordpress.com/)" and "[lecture
  notes](http://eccc.hpi-web.de/resources/pdf/cohen.pdf)".
  ID-CORRECTED: the author's own teaching page renders the title
  ending "NEXP not in ACC" (no "0"), not the supplied "NEXP not in
  ACC0".
- ECCC static landing NOT-OPENED as content: fetch of
  https://eccc.weizmann.ac.il/static/books/A_taste_of_Curcuit_Complexity
  returned the institute maintenance page: "Our website is temporarily
  unavailable" / "We are in the process of updating our web servers.
  This can take several hours."
- Search-only evidence (labelled; searches: exact supplied title with
  Cohen Goldreich; item-driven follow-ups): ECCC books index snippet
  "Gil Cohen: ### A taste of Curcuit Complexity Pivoted at NEXP ⊄ ACC0
  (and more) - [Complete Lecture Script as PDF](/resources/pdf/cohen.pdf)";
  Oded Goldreich choices-index snippet "Lower Bounds (2) Non-Uniform
  ACC Circuit Lower" and "[Discusson with Gil, Aug 31, 2013] (CT) A
  taste of Circuit Complexity Pivoted at NEXP not in ACC0 (and more) by
  Gil Cohen See my comments."; note-foreword snippet "I would like to
  thank Oded Goldreich for coining the title of these notes and for his
  advice and guidance to publish them."
- ID-CORRECTED attribution: opened + indexed text supports "by Gil
  Cohen, title coined with Goldreich's advice/comments", not
  Cohen-Goldreich co-authorship. This pass does not upgrade the
  supplied "Gil Cohen / Oded Goldreich" author line.

### Item 3. Limaye "NEXP is not contained in ACC0" (PDF)

- EXISTS-NOT-OPENED. Per the PDF rule no fetch of the PDF URL was
  attempted; its contents are not cited anywhere below.
- ID-CORRECTED host (search-only): the supplied host
  tifr.res.in/~prahladh/mysore2011/ appears in the search index for the
  workshop abstracts page, while the indexed PDF URL is
  https://www.tcs.tifr.res.in/~prahladh/mysore2011/limaye-W_NEXP_ACC0.pdf
  (search: `"NEXP is not contained in ACC0" Limaye Mysore 2011
  limaye-W_NEXP_ACC0.pdf`).
- Search-only snippets (labelled search-only, existence evidence only):
  PDF index entry "NEXP is not contained in ACC 0 Nutan Limaye Indian
  Institute of Technology, An outline of the proof by Ryan Williams
  May 6, 2011 Nutan (IITB) ..."; workshop abstracts index entry
  "Nutan Limaye (IIT Bombay) Williams, NEXP is not contained in ACC0
  [slides (pdf)] Abstract: In 2010, Ryan Williams proved an
  unconditional separation between NEXP and ACC0. In this talk we
  outline the".
- The one HTML fetch attempted for this item, the workshop abstracts
  page https://tifr.res.in/~prahladh/mysore2011/abstracts.html, failed
  verbatim: "Unable to fetch
  https://tifr.res.in/~prahladh/mysore2011/abstracts.html". It is
  therefore cited only as a search index entry, never as opened text.

### Item 4. Tell Toronto 2025 lecture 11 "Lower bounds for TC0"

- Contents/title EXISTS-NOT-OPENED. Per the PDF rule no fetch of the
  lecture PDF was attempted; no frontier-status quote from the lecture
  is used below.
- VERIFIED-OPENED directory listings (HTML text pages):
  https://www.cs.toronto.edu/~roei/ returned "Index of /~roei" with
  entry "[DIR] 2025 alg lbs/ 2026-03-31 09:16";
  https://www.cs.toronto.edu/~roei/2025%20alg%20lbs/ returned "Index of
  /~roei/2025 alg lbs" listing "lecture 11.pdf (lecture%2011.pdf) |
  2026-03-31 09:16 | 230K" alongside lectures 1-10. This proves a
  lecture-11 PDF file exists in that folder; it does not prove its
  title or contents.
- Searches tried for the supplied title, none returning a lecture-11
  title line (all labelled search-only, none cited as lecture text):
  `Roei Tell Toronto 2025 "Lower bounds for TC0" lecture 11`;
  `site:cs.toronto.edu/~roei 2025 "lecture 11"`;
  `"lecture 11.pdf" "TC0" Tell Toronto`;
  `"Roei Tell" Toronto course 2025 algorithmic lower bounds lecture
  notes TC0`; `"Lower bounds for TC0" "Roei Tell" lecture`.
  Returned hits were other Tell TC0 work (e.g. the 2019 Chen-Tell
  STOC paper) and unrelated Toronto lecture pages.
- Verdict: NOT-FOUND for the lecture title under the searches named;
  EXISTS-NOT-OPENED for the lecture-11 PDF file itself (directory
  listing opened, PDF not fetched). Never ABSENT.

### Item 5. Simons boot camp page

- VERIFIED-OPENED https://simons.berkeley.edu/algorithms-lower-bounds-basic-connections:
  heading "Algorithms and Lower Bounds: Basic Connections"; lecture
  list returned verbatim: "Lecture 1: Circuit Analysis Algorithms",
  "Lecture 2: Circuit Complexity and Connections I", "Lecture 3:
  Circuit Complexity and Connections II", "Lecture 4: Proof of NEXP
  Not in ACC"; "Speaker: Ryan Williams, Stanford University";
  "This series of talks was part of the Fine-Grained Complexity and
  Algorithm Design Boot Camp."
- Scope lines returned: "surveying many known algorithmic results in
  circuit analysis and lower bound results in circuit complexity,
  along with intriguing logical connections that have been developed
  between the two areas."; "we will cover a proof of the result that
  non-deterministic exponential time does not have ACC0 circuits of
  polynomial size, via an algorithm for solving the satisfiability
  problem on ACC0 circuits."

### Item 6. Williams "A Dogged Pursuit For Satisfaction" (video metadata only)

- VERIFIED-OPENED via YouTube oEmbed metadata
  https://www.youtube.com/oembed?url=https://www.youtube.com/watch?v=qQZL-gYG7pk&format=json,
  which returned: "\"title\":\"A Dogged Pursuit For Satisfaction–Ryan
  Williams (MIT CSAIL)\"", "\"author_name\":\"Paul G. Allen School\"",
  "\"author_url\":\"https://www.youtube.com/@uwcse\"".
- The watch-page fetch itself returned no title/channel text (only
  YouTube footer links such as "[Terms](/t/terms)[Privacy](/t/privacy)"),
  and the youtu.be short-link fetch returned the same footer-only text.
  Title/channel above come from oEmbed only.
- Metadata limits: oEmbed returns no date, so "UW 2024" is not confirmed
  by opened metadata (channel "Paul G. Allen School" is the UW school
  channel the author_url points at, but the year is not in the returned
  text). No transcript claim is made in this pass; the in-session
  user-supplied transcript keeps its existing provenance unchanged.

### Item 7. Books (publisher landing scopes only)

7a. Jukna, Boolean Function Complexity — VERIFIED-OPENED.
- Springer landing https://link.springer.com/book/9783642245077
  returned: "Boolean Function Complexity / Advances and Frontiers",
  "Authors: Stasys Jukna", "Part of the book series: Algorithms and
  Combinatorics (AC, volume 27)"; scope line: "This book is a
  comprehensive description of basic lower bound arguments, covering
  many of the gems of this “complexity Waterloo”".
- Table-of-contents heading returned verbatim: "Bounded Depth
  Circuits", with chapter lines "Depth-3 Circuits - Stasys Jukna -
  Pages 303-338", "Large-Depth Circuits - Stasys Jukna - Pages
  339-369", "Circuits with Arbitrary Gates - Stasys Jukna - Pages
  371-402".
- ID-CORRECTED (numeral only): the landing renders that block as the
  5th top-level block ("5. Bounded Depth Circuits", front matter at
  Pages 301-301) while its chapter URLs carry the /4/ sequence
  (…_11, …_12, …_13 under bfm:978-3-642-24508-4/4/1). Cite the heading
  and chapters as opened; do not assert a "Part IV" numeral from this
  landing without naming which numbering is meant.

7b. Wigderson, Mathematics and Computation Ch.5 — EXISTS-NOT-OPENED
(publisher landing); Ch.5 scope search-only.
- Publisher landing fetches failed verbatim, twice:
  "Unable to fetch
  https://press.princeton.edu/books/hardcover/9780691189130/mathematics-and-computation"
  and "Unable to fetch
  https://press.princeton.edu/books/ebook/9780691192543/mathematics-and-computation-pdf".
  No Princeton University Press scope text is quoted below.
- VERIFIED-OPENED (thin) DOI chapter landing: fetch of
  https://doi.org/10.1515/9780691192543-002 returned only the citation
  line "(Ed.). (2019). 1. Introduction. Mathematics and Computation,
  1–13. https://doi.org/10.1515/9780691192543-002" — this identifies
  Chapter 1, not Chapter 5, and is recorded only to show the DOI
  resolver path was opened.
- Search-only evidence (labelled; searches: `site:press.princeton.edu
  "Mathematics and Computation" Wigderson`; `"Mathematics and
  Computation" Wigderson "Chapter 5" lower bounds circuits contents`):
  Princeton index snippet "Avi Wigderson takes a sweeping survey of
  complexity theory, emphasizing the field’s insights and challenges."
  (publisher landing, not opened); author-hosted book PDF index snippet
  "Hardness and the difficulties it presents Chapter 5 discusses lower
  bounds—the major challenge of proving that P is different from NP,
  and more generally, proving that some natural computational problems
  are hard. Central to this section is the model of Boolean circuits,
  a “hardware” analog of Turing machines."
- Verdict: book existence and Ch.5 scope rest on search-only snippets;
  the publisher landing itself was not opened. Do not cite Ch.5 scope
  as publisher-verified text.

## BRIDGE USE

- Tier A primary citation upgrade (item 1): the STOC 2014 DOI is now
  Tier-A citable in the exact opened form — DOI resolver citation
  "Williams, R. (2014). New algorithms and lower bounds for circuits
  with linear threshold gates. Proceedings of the Forty-Sixth Annual
  ACM Symposium on Theory of Computing, 194–202." plus the opened
  arXiv:1401.2444 abstract lines (ACC ∘ THR definition; "NEXP does not
  have quasi-polynomial size ACC ∘ THR circuits"). The ACM landing
  page itself was NOT opened (fetch failure recorded verbatim), so no
  ACM abstract wording may be attributed. This upgrades the round-1
  "cite DOI" instruction from search-record status to opened-text
  status; it does not change any conditional hypothesis term.
- B3c frontier status update (item 4): NONE licensed by contents. The
  opened directory listing proves only that "lecture 11.pdf | 230K"
  exists under /~roei/2025 alg lbs/; the supplied title "Lower bounds
  for TC0" was NOT-FOUND under the five named searches and the PDF was
  not fetched. B3c may record "Tell 2025 alg lbs lecture-11 file
  exists (230K, listing opened 2026-03-31 timestamp); contents and
  title unverified" and nothing stronger. No TC0 frontier-status quote
  from Tell 2025 enters any hypothesis.
- B4 equivalence intuition sources (items 2, 3): named as intuition
  sources only, at the grades opened. Cohen: author teaching page
  opened (title/course/notes links); Goldreich role corrected to
  title-coining/commentary (search-only snippets labelled). Limaye:
  existence search-only (workshop PDF index entry + abstracts index
  entry, host corrected to www.tcs.tifr.res.in in the index); contents
  not cited. Neither source may be quoted for any B4 equivalence step;
  B4 remains exactly as discharged/remaining in loop_bridgeequiv_02.
- Simons boot camp (item 5) and Jukna landing (7a) are opened-text
  scope anchors for the reading path only; Wigderson Ch.5 (7b) stays
  search-only until a publisher landing actually opens. The YouTube
  item (6) contributes title/channel metadata only; the transcript's
  provenance is unchanged by this pass.

## VERDICT

VERIFIED-OPENED: item 1 (DOI citation + arXiv abs; ACM landing fetch
failed verbatim), item 5 (Simons lecture list), item 6 (oEmbed
title/channel only), item 7a (Springer landing scope/TOC).
EXISTS-NOT-OPENED: item 2 supplied wisdom page (fetch failed x2;
author teaching page opened instead, attribution ID-CORRECTED),
item 3 Limaye PDF (not fetched per rule; host ID-CORRECTED in index;
workshop abstracts fetch failed verbatim), item 4 Tell lecture-11 PDF
contents (directory listing opened; title NOT-FOUND under named
searches), item 7b Wigderson publisher landing (fetch failed x2;
Ch.5 scope search-only). No PDF URL was fetched in this pass.
Records only: no Lean file was edited (FrontierTierShadow.lean is
owned by a concurrent room and was not touched); no quote here
strengthens a named hypothesis beyond the citation-status mapping
above. No P=NP or P!=NP claim, no circuit lower bound claim.

Closures searched: DOI resolver + ACM landing + arXiv abs (item 1);
wisdom https/http + gilcohen.org/teaching + ECCC static landing +
exact-title searches (item 2); exact-title/filename search + workshop
abstracts fetch (item 3); five named Tell searches + two Toronto
directory listings (item 4); Simons page (item 5); oEmbed + watch-page
+ short-link fetches + video-id search (item 6); Springer landing
(7a); Princeton UP hardcover+ebook landings + DOI chapter landing +
two named searches (7b). Not searched: any PDF content, print-only
sources, or pages behind the recorded fetch failures beyond the
alternate text pages named.
