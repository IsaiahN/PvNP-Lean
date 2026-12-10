# Q-COCERT — THE MAXIMALITY CO-CERTIFICATE QUESTION (the instrument
# end-to-end search-freeness; the Campaign VCs verification-compression
# theme turned on the supply line's own instrument; the gate is MET — the
# supply numbers banked)

Written 2026-12-08. Subagent pass, Python only, over the held banked data +
the design pass. NO LEAN BUILD. NO P=NP OR P!=NP CLAIM — the co-certificate
is about the TOYS' instrument (the decode algebra's own strings, widths
6..17, 2-variable circuits, k <= 14 packings); the filters remain filters.
This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session
stamps).

Bank list: `scripts/q_cocert.py` -> `scripts/q_cocert_out.json`, log
`Temp\opencode\cocert_main.log` (compute **2.3 s** — the checker runs at
every banked cell), and this file. Consumed VERBATIM (no hypergraph
re-derivation anywhere): `q35_curve_out.json` lane-1 profiles (88 cells,
widths 6..17), `scripts/q47_codesign_out.json` profiles (the
18-arrangement space), `q39_telemetry_out.json` (the law's readings for the
cross-check), `q34_supply_out.json` (the walls anchors). The only predicate
oracle is the banked `f` (`wf_v3_attempt.ftab_for`); the checker's
f-evaluations are COUNTED per cell (R1's metric).

---

## The header

```
DECIDES:      is there a CO-CERTIFICATE for maximality — a checkable object
              proving a packing is max — so the supply curve becomes
              readable WITHOUT SEARCH at every window where a maximal
              certificate exists?  MEASURED over ALL 106 banked cells (88
              Q35 lane-1 + 18 Q47 arrangements):  THE K-PAIR (P, T) — the
              max packing P together with a SAME-SIZE transversal T of the
              realized hypergraph — is the co-certificate, and it exists at
              106/106 banked cells (tau = nu EVERYWHERE: Q47's 18/18 König
              pairing extended to the full grid; the structural certificate
              nu = s1 + H asserted 106/106).  ITS CHECK IS IMPLEMENTED AND
              RUN (R1): real f-evaluations through the banked ftab at every
              cell; cost = m + 2^(n−m) − 1 f-evals + O(m²) arithmetic —
              exponential in the single GAP g = n − m ALONE (max g = 8 at
              the banked cells: 255 T-side calls), INDEPENDENT of the 2^n
              realized-mask scan, the 2^n-state packing DP, and the tau
              subset scan (compression x8 .. x12,483; the walls carrier:
              170,275 -> 136 f-calls, x1,252).  Form (a) — the contrastive-
              bound tightness, the SCAN-FREE degenerate case (O(n) f-evals)
              — covers 12/106 cells, and its per-window coverage reproduces
              Q35's ceiling-tight column EXACTLY (tight at the k-carriers
              of n = 8, 9, 11, 12, 13, 14, 16; loose at 6, 7, 10, 15, 17).
              The W2 fractional dual closes EXACTLY at 67/67 measured
              harvests (rational verification both ways).  R2 discharged
              with a NAMED DISTINCTION: the bipartite object is the
              POSITION graph (masks as edges — bipartite at 41/41 two-set
              cells), NOT the conflict graph (masks as vertices — NON-
              bipartite at 6/41, including the walls class's own
              {8,9},{8,14},{8,12} triangle, banked as odd-cycle witnesses);
              König's CONCLUSION (min integral cover = H) holds at 41/41.
              VERDICT: (a)-the-certificate EXISTS — the supply number m is
              certificate-readable at EVERY banked cell, scan-free at 12,
              gap-exponential (2^g, g <= 8) at the rest; the maximality is
              NO LONGER search-certified at the toy — it is CO-CERTIFIED.
              The residual search: the certificate must be FOUND once (the
              exact stage), and the WINDOW-level k(n) claim retains the |I|
              census (O(n·2^n)) — the co-certificate kills the packing
              search (DP/DFS/tau-scan), not the census.
HOURS:        one session, Python only (~2.3 s compute; the instrument +
              the checker + analysis + bank; no builds).
PRIOR CASE:   Run 887 / Q39 (the law mu_C_cert = m + Σ(√|a_j| − 1) +
              log2(H+2), 0 violations over 106 full-cut enumerations; THE
              HONEST NOTE this pass answers: "maximality itself is
              search-certified — for arbitrary carried certificates the
              reading prices the certificate's own mass; THERE THE SUPPLY
              STAYS SEARCH-ONLY"); Run 883 / Q35 (k(n) EXACT at 12 widths;
              the contrastive bound m <= |I| + floor((n−|I|)/2); the
              ceiling-tight column); Run 879c / Q47 (nu = tau at ALL 18
              arrangements — the König pairing; the structural certificate
              nu = s1 + H); Run 877 / Q34 (the supply ceiling STRUCTURAL:
              11 minimal masks, nu = 6+3, tau = 9 pinned); Campaign VCs
              (the certificate-coverage map: W1 harvest / W2 fractional /
              W3 embedding / W4 per-cell hunt — the selector = the
              certificate boundary).
ANALOGUE:     the LP-duality certificate tradition — a primal-feasible
              packing plus a dual-feasible cover of EQUAL WEIGHT proves
              optimality of BOTH by weak duality (the certificate pair is
              self-verifying); König's theorem is the integral bipartite
              special case; the record's own nu = tau pairing (Q47) was
              the shadow of exactly this object, observed but never made
              into a checkable thing.  Q39's bracket (m ∈ [mu − 3.565,
              mu − 1] at maximal certificates, the maximality itself
              search-certified) is here CLOSED from below: the maximality
              joins the reading inside the certificate.
LIMIT:        toy scale (n <= 17; every cell the decode algebra's own
              strings through the banked f); the check is exponential in
              the gap g = n − m (NOT poly in n in general — poly only
              where the packing is rich; at the banked cells g <= 8, and
              the toy's own growth law k ~ 0.9n is WHY the maxima's gap
              stays 1-3); the certificate must be FOUND by a search once —
              the co-certificate makes CHECKING cheap, not finding; the
              window-level k(n) read retains the exhaustive |I| census
              (O(n·2^n) f-evals, Q35's 1.4 s for all widths) — no
              per-carrier certificate removes it; the W2 LP verifications
              snap solver output to rationals and verify EXACTLY in
              Fraction arithmetic (the snap failing is a named
              unresolved branch — it never fired); the q39 mu_cert
              cross-check tolerance is 1e-5 (the banked values are stored
              6-dp rounded; the law itself was verified at 1e-9 in Q39).
```

---

# PART I — THE DESIGN PASS: WHAT A CO-CERTIFICATE COULD BE

**The object to certify.** For a carrier z at width n: the hypergraph
H(z) = {v ^ z : f(v) = 0, v != z} (the banked keying-invariant object); the
supply m = nu(z) = the max number of pairwise-disjoint realized masks. The
banked exact stage certifies m by SEARCH: the 2^n realized-mask scan, the
minimal-mask reduction, the tau ascending subset scan (39,203 subsets at
the walls carrier), and the 2^n-state packing DP + pruned DFS. A
CO-CERTIFICATE is an object a CHECKER can verify faster than that search —
ideally without the 2^n scan at all.

**Four candidate forms, all built from the record's own machinery — and
one LP frame that unifies them.** The packing LP: max Σ x_A over realized
masks A s.t. Σ_{A ∋ p} x_A <= 1. Its dual: min Σ y_p s.t. Σ_{p ∈ A} y_p >= 1
for every realized mask, y >= 0. ANY primal-feasible packing P and ANY
dual-feasible y with |P| = Σ y pin m = |P| = Σ y EXACTLY (weak duality:
|P| <= m <= Σ y). The four forms are four (P, y) pairs:

1. **(a) THE CONTRASTIVE-BOUND TIGHTNESS CERTIFICATE** — y = (1 on I, 1/2
   on the complement). Feasibility is an ARITHMETIC IDENTITY (every
   realized mask either contains a contrastive position — covered by the 1
   — or has size >= 2 inside the complement — covered by 1/2 + 1/2), so
   Σ y = |I| + floor((n−|I|)/2) = Q35's contrastive bound. A packing
   MEETING the bound is max BY THE BOUND. **The check is SCAN-FREE**: the
   exact |I| costs n + 1 f-evals (I is DEFINED by the single-bit flips:
   i ∈ I ⟺ f(z ^ e_i) = 0), each atom's realization costs 1 f-eval,
   disjointness is O(m²) arithmetic — O(n) f-evals total, poly in n, no
   2^n anywhere. Exists exactly where the packing MEETS the bound.
2. **(b) THE MINIMAL-MASK CONFLICT CERTIFICATE** (Q34/Q47's structural
   form nu = s1 + H) — the minimal-mask list + the conflict structure +
   the harvest family + the claim H. For two-set conflict structures the
   harvest is a MATCHING in the position graph, checkable in closed form
   via a cover (below). TIER-2: poly in the certificate GIVEN the
   minimal-mask list — but the list's completeness verification is the
   2^n scan. It compresses the tau subset-scan and the DP; it does not
   remove the scan.
3. **(c) THE LP/FRACTIONAL DUAL** (Campaign VC's W2 class) — any feasible
   fractional y with Σ y = |P|. König's theorem is the INTEGRAL special
   case for two-set structures with a bipartite POSITION graph: min
   vertex cover = max matching, the dual solution then integral.
   TIER-2 (same scan note as (b)).
4. **(d) THE K-PAIR (P, T) — the new object, the record's own nu = tau
   pairing MADE INTO A CHECKABLE THING.** P = the packing (realized,
   pairwise disjoint, |P| = m); T = a transversal of the realized
   hypergraph (T hits every realized mask) with |T| = m. The lemma
   **tau >= nu** (a transversal meets each member of a disjoint family in
   a DISTINCT position — pure arithmetic, no hypergraph theory) gives
   m >= |P| and m <= tau <= |T|; with |P| = |T| both pin m EXACTLY. The
   check (IMPLEMENTED, Part III): |P| realization f-evals + disjointness +
   **the T-side: f(z ^ A) = 1 for every nonempty A ⊆ [n] \ T** — the
   sub-cube avoiding T, exactly 2^(n−|T|) − 1 f-evals. NO minimal-mask
   theory, NO scan, NO DP — the transversal property is verified directly
   on the sub-cube. Cost = m + 2^(n−m) − 1 f-evals: exponential in the
   single gap g = n − m and in NOTHING ELSE.

The honest tiering falls out of the frame: (a) is scan-free (poly in n);
(d) is 2^g in the gap g = n − m (and g is small exactly at the rich
carriers the supply curve's maxima live on); (b)/(c) compress the packing
search but stand on the 2^n scan through the minimal-mask list.

---

# PART II — THE ANCHORS (every banked receipt reproduced before any new number)

- **The walls carrier `1011100111010011`** (q34 receipts, verbatim
  fields): 31,927 realized / 11 minimal / tau 9 / nu 9 / s1 6 / H 3 —
  reproduced.
- **The structural certificate nu = s1 + H: 106/106 banked cells** (the
  banked `certificate_ok` asserted per cell; |tau_witness| = tau
  everywhere).
- **tau = nu: 106/106 banked cells** — Q47's 18/18 König pairing extended
  to the full grid (88 Q35 + 18 Q47). This is the precondition that makes
  the K-pair exist, and it holds EVERYWHERE banked.
- **The Q39 law re-anchored from the certificate's own atoms**: mu_C_cert
  = m + Σ(√|a_j| − 1) + log2(H+2) recomputed with m = |P|, the atom sizes
  = P's mask sizes, H = |P| − s1 — **88/88 q35 cells and 18/18 q47
  arrangements agree with the banked readings** (tolerance 1e-5 against
  the 6-dp-rounded banked values; the law itself was verified at 1e-9 in
  Q39). Every input of the law is certificate-determined.

---

# PART III — THE K-PAIR (the fresh named object) AND ITS IMPLEMENTED CHECK

**The certificate** (P, T): P = the banked packing family (the s1 realized
singletons + the harvest family, pairwise disjoint, |P| = m = s1 + H);
T = the banked tau witness (|T| = tau). The pairing precondition tau = nu
makes |T| = |P|.

**The checker** (`k_check` in `scripts/q_cocert.py`, run at EVERY banked
cell with real f-evaluations through the banked ftab):

1. every atom of P realized: f(z ^ A) = 0 — m f-evals;
2. P pairwise disjoint — arithmetic;
3. |P| = |T| — arithmetic;
4. **T is a transversal: f(z ^ A) = 1 for EVERY nonempty A ⊆ [n] \ T** —
   2^(n−|T|) − 1 f-evals (the sub-cube avoiding T; a realized mask in
   that sub-cube would be an unhit one).

Then m >= |P| (a realized disjoint family) and m <= tau <= |T| (the
distinct-position lemma), so **m = |P| = |T|**. The check is COMPLETE and
SOUND given the oracle f: it proves the supply number from scratch. The
cost unit is the f-evaluation (each a poly parse of the toy's own
predicate); no 2^n scan, no DP, no subset scan is touched.

**Measured** (R1 discharged — implemented AND run): the walls carrier
check = 9 (P-side) + 127 (T-side, n − m = 7) = **136 f-evals** against the
exact stage's 170,275-call model (2^16 scan + 2^16 DP + the banked
39,203-subset tau scan) — **compression x1,252**. The certificate itself
is ~77 bits (two n-bit masks + the atom partition): *the walls number
m = 9 is co-certified by about ten bytes, checked in 136 predicate
calls.*

---

# PART IV — THE MEASUREMENT (the coverage, the costs, the window table)

## §1 The window table (each window's k-carrier, certificate-checked)

| n | k(n) | k-carrier | K-cert | (a)-tight | check (f-calls) | gap g | compression |
|---|---|---|---|---|---|---|---|
| 6 | 3 | `100000` | YES | no | 10 | 3 | x12.8 |
| 7 | 5 | `1010010` | YES | no | 8 | 2 | x32.0 |
| 8 | 7 | `10101000` | YES | **YES** | 8 | 1 | x64.0 |
| 9 | 8 | `111100000` | YES | **YES** | 9 | 1 | x113.8 |
| 10 | 7 | `1011001100` | YES | no | 14 | 3 | x146.3 |
| 11 | 9 | `10110100000` | YES | **YES** | 12 | 2 | x341.3 |
| 12 | 10 | `101010101000` | YES | **YES** | 13 | 2 | x630.2 |
| 13 | 11 | `1010111100000` | YES | **YES** | 14 | 2 | x1170.3 |
| 14 | 12 | `11111110000000` | YES | **YES** | 15 | 2 | x2184.5 |
| 15 | 12 | `110100111010010` | YES | no | 19 | 3 | x3449.3 |
| 16 | 14 | `1101001111100010` | YES | **YES** | 17 | 2 | x7710.1 |
| 17 | 14 | `10111101010100000` | YES | no | 21 | 3 | x12483.0 |

**Form (a)'s per-window coverage reproduces Q35's ceiling-tight column
EXACTLY**: scan-free co-certification at the k-carriers of the 7 tight
windows (n = 8, 9, 11, 12, 13, 14, 16 — where the k-carrier ATTAINS the
exhaustive contrastive ceiling), and never at the 5 loose ones (n = 6, 7,
10, 15, 17 — where the harvest shortfall keeps the bound loose). Two
instruments, one column.

## §2 The named cells

| cell | n | m | K-cert | (a)-tight | check (f-calls) | compression |
|---|---|---|---|---|---|---|
| the walls carrier (TS4 C3b pick) | 16 | 9 | YES | no | **136** | x1,252 |
| the pad lift (n=17) | 17 | 9 | YES | no | **264** | x1,241 |
| the TS1 pick | 15 | 10 | YES | no | 41 | x2,155 |
| the TS2 pick | 16 | 13 | YES | no | 20 | x8,514 |
| the TS3 pick | 16 | 13 | YES | **YES** | 20 | x8,514 |
| the n=16 window ceiling | 16 | 14 | YES | **YES** | 17 | x7,710 |
| the n=17 window ceiling | 17 | 14 | YES | no | 21 | x12,483 |

## §3 The coverage (the certificate-coverage map's Lane 1, measured)

- **Form (d), the K-pair: 106/106 = 1.000.** Every banked (window,
  carrier) cell carries a checkable maximality co-certificate.
- **Form (a), scan-free: 12/106 = 0.113** (10 distinct carriers; the
  ceiling-tight k-carriers plus `1110011001010011` and `1101011100010011`).
- **Form (c), the W2 fractional dual at the harvest: 67/67 multi-mask
  cells TIGHT** (exact rational verification both ways: a feasible y with
  Σ y = H found and Fraction-verified at every measured harvest; the
  no-case dual λ > H never needed).
- **UNION coverage: 106/106.** At every banked cell SOME co-certificate
  exists; the tiers differ (scan-free at 12, 2^g at the rest).

## §4 The check-cost tail (the resisting structure NAMED)

The gap histogram over all 106 cells: g = n − m ∈ {1: 2, 2: 7, 3: 36,
4: 33, 5: 3, 6: 6, 7: 18, 8: 1}. The tail is the LOW-SUPPLY cells: g = 7
at 18 cells (the s1 = 6 carriers at n = 16/17 — the walls class and its
kin: the complement is 10 positions wide, the harvest only 3) and g = 8
at the pad lift. The mechanism: **g = n − m = (n − s1) − H — exactly the
harvest's distance from covering the whole singleton complement**, the
same quantity whose positivity makes form (a) loose (Q35's "the harvest
term not attainable"). ONE structural parameter — the harvest shortfall
against the complement — governs BOTH the scan-free coverage of (a) AND
the exponential tail of (d). The resisting cells are the
LOW-CONTRASTIVE-COUNT carriers: the singleton bottleneck Q35 named as the
ceiling's cause, re-read here as the certificate-check-cost parameter.

---

# PART V — R2: THE BIPARTITE VERIFICATION (the König route's object named)

The prompt's refuter: "a non-bipartite conflict graph claimed bipartite is
the refuter firing." Measured per two-set cell (41 cells carry only
two-set minimal multi-masks; 26 carry size-3 masks — there the
position-graph route does not apply and the W2 LP covers them):

- **The POSITION graph (masks as EDGES; vertices = positions; the harvest
  = a matching): bipartite at 41/41.** Every measured two-set conflict
  structure is a bipartite graph — forests and near-forests (the walls
  carrier's position graph is a forest: the edge {3,4}, the star at 8
  onto {9,12,14}, the edge {11,12}).
- **The CONFLICT graph (masks as VERTICES; edge = share a position):
  bipartite at only 35/41.** The 6 exceptions banked with explicit
  odd-cycle witnesses — and they include THE WALLS CLASS ITSELF: the
  three two-sets {8,9},{8,14},{8,12} all share position 8, a conflict-
  graph TRIANGLE (the same triangle at `1011100111010011`,
  `1110010111010011`, the pad lift, and the n=10 cell `1010010000`).
- **König's CONCLUSION — min integral vertex cover of the position graph
  = H — holds at 41/41 two-set cells** (cover witnesses banked; at the
  walls carrier the cover {4, 8, 11} of size 3 = H). In this measured
  set the conclusion never holds without the bipartite premise
  (0 counterexamples) — the route is sound here precisely because the
  position graphs ARE bipartite.

**The named distinction (R2's discharge):** the record's König-pairing
language runs through the POSITION graph (masks as edges), NOT the
conflict graph (masks as vertices). At the walls carrier the conflict
graph is NON-bipartite (the star's triangle) while the position graph is
bipartite (a forest) — a reading that had claimed the conflict graph
bipartite would have been the refuter FIRING. The route survives because
the correct object is bipartite everywhere measured.

---

# PART VI — THE CONSEQUENCE: THE READING CHAIN IS CERTIFICATE-READABLE

Q39's law: mu_C_cert = m + Σ_j(√|a_j| − 1) + log2(H + 2), with the honest
note that the reading's SUPPLY term was search-certified. With the K-pair
banked at a cell, **every term of the law is read off the certificate**:
m = |P| (co-certified), the atom sizes = P's mask sizes (carried), H =
|P| − s1 (carried). Measured: the law's value recomputed from the
certificate alone agrees with the banked 2^n-cut rank-enumeration reading
at 88/88 + 18/18 cells. So the full chain —

**certificate (P, T) -> (m, shape) -> the Q39 law -> mu_C_cert -> the
supply/deficit arithmetic**

— runs WITHOUT the 2^n rank enumeration, WITHOUT the packing DP/DFS, and
WITHOUT the tau subset scan. The one residual at the WINDOW level: k(n) =
max_z m(z) still needs the exhaustive |I| census (O(n·2^n) f-evals,
Q35's 1.4 s for all twelve widths) for the upper bound maxUB(n) — the
co-certificate kills the packing search, not the census.

---

# PART VII — THE VERDICT

**(a) THE CO-CERTIFICATE EXISTS — the supply curve's per-cell numbers are
certificate-readable at every banked cell; the maximality is no longer
search-certified at the toy. It is CO-CERTIFIED.**

1. **The object: the K-pair (P, T)** — the record's own nu = tau pairing
   (Q47's 18/18, here 106/106) made into a checkable thing. Its check is
   IMPLEMENTED and RUN at all 106 cells (R1): m + 2^(n−m) − 1 f-evals,
   max 264 at the banked cells, compression x8..x12,483 against the exact
   stage. The check is exponential in the gap g = n − m and in nothing
   else — and the toy's own growth law (k ~ 0.9n, Q35) is why the
   maxima's gap stays 1–3: **the cells the supply curve cares about are
   exactly the cells where the check is near-poly.**
2. **The scan-free tier is real but narrow**: form (a) at 12/106 cells,
   reproducing Q35's ceiling-tight column window-for-window. Where it
   fires, the supply number is readable in O(n) f-evals with NO 2^n
   anywhere.
3. **The fractional tier never gaps**: the W2 dual closes exactly at
   67/67 measured harvests (rational verification both ways) — the
   Campaign VC W2 class is BANKED LIVE on this instrument, with the
   honest tier-2 note (its verification stands on the minimal-mask list,
   i.e. the scan).
4. **The resisting structure is named and it is NOT tau > nu** (that
   never happens in the banked grid): the resistance is (i) the
   check-cost tail g = (n − s1) − H — the harvest shortfall against the
   singleton complement, largest at the low-contrastive carriers (the
   walls class's own g = 7–8, 2^7..2^8 T-side calls — still 512–1024x
   below the scan); and (ii) the window-level |I| census, which no
   per-carrier certificate removes. The map's next row is therefore not
   a cell class but a COST GRADIENT: coverage 1.000, check cost 2^g with
   g the harvest shortfall.
5. **What the co-certificate does not do (the honest ledger)**: it does
   not make FINDING the certificate free — the exact stage finds (P, T)
   once and banks it; the co-certificate makes CHECKING and RE-VERIFICATION
   cheap (the verification-compression theme, now with a measured
   x8..x12,483); it does not remove the window census; and it is a TOY
   instrument throughout — no P=NP or P!=NP claim of any kind, the
   filters remain filters.

**One sentence:** *the co-certificate is the K-pair (P, T) — the maximal
packing plus a same-size transversal, the record's own nu = tau pairing
turned into an object — it exists and its check RUNS at all 106 banked
cells (m + 2^(n−m) − 1 f-evals, x8..x12,483 compression, scan-free at the
12 cells where the contrastive bound is tight, the bipartite object
named as the position graph 41/41 against the conflict graph's 6 banked
triangles), so Q39's honest note reverses at the toy: at every window
where a maximal certificate exists, the supply number — and through the
law, the whole reading mu_C_cert — is certificate-readable without the
packing search, the residual cost living in the gap g = (n − s1) − H and
in the window census alone.*

---

## The refuters (pre-registered / honored)

1. **R1 (the check implemented and measured — HONORED, discharged).** The
   K-check is code in `scripts/q_cocert.py`, run with real f-evaluations
   through the banked ftab at EVERY banked cell; the f-call counts and
   the compression factors are banked per cell. A claim without the
   implementation would have been the refuter firing; the implementation
   also caught nothing wrong — 106/106 checks PASSED (the banked tau
   witnesses are genuine transversals; the convention conversion
   position-mask -> flip-integer verified in the pass at every cell).
2. **R2 (per-carrier bipartite verification — HONORED, discharged with a
   named distinction).** BOTH graphs measured per two-set cell: the
   position graph bipartite 41/41 (2-coloring witnesses banked), the
   conflict graph NON-bipartite at 6/41 (odd-cycle witnesses banked,
   including the walls class's {8,9},{8,14},{8,12} triangle). The
   record's König route is sound because its object — the position graph
   — is the bipartite one; a claim on the conflict graph would have been
   the refuter firing at the walls carrier itself.
3. **The exactness refuter.** The W2 LP results are snapped to rationals
   and verified EXACTLY in Fraction arithmetic (feasibility and the
   weight); the no-case (dual λ > H) is likewise exact-verified. The
   snap-failure branch (named `lp_unresolved`) never fired.
4. **The transcription refuter (carried norm).** The position-mask
   convention (bit i = string index i) is the banked q47/q35 convention;
   the checker's flip-integer conversion replicates q47's lines 200-201
   verbatim and is exercised 106 times — a convention slip would have
   failed the checks.
5. **The law-rounding refuter (small, named).** The q39 banked mu_cert
   values are stored 6-dp rounded; the cross-check tolerance is 1e-5
   (the law itself was verified at 1e-9 in Q39's own instrument). No
   verdict rests on the rounding.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. The
K-pair's check is exponential in the gap g = n − m — poly in n only where
the packing is rich (at the banked cells g <= 8; the growth law keeps the
maxima's gap at 1–3) — and the honest reading of "readable without
search" is TIERED: scan-free at 12/106, gap-exponential at the rest,
window-census-retained at every window. The certificate is FOUND once by
the exact stage (the search is not eliminated — it is AMORTIZED); the
co-certificate's claim is about CHECKING. The W2 LP route at the 26
three-set cells uses a numerical solver whose output is exactly verified
or discarded; the toy-scale LIMIT stands (n <= 17, the decode algebra's
own strings through the banked f). The A_max lane and the corpus rung
lane are NOT re-priced here (their supplies are cover/alpha numbers on
different hypergraphs — the co-certificate question was posed on the
banked carrier cells and answered there). Prior cases: Run 887 (Q39, the
law + the honest note this pass reverses), Run 883 (Q35, the bound + the
tight column this pass reproduces), Run 879c (Q47, the pairing this pass
makes into an object), Run 877 (Q34, the structural certificate),
Campaign VCs (the coverage map this pass measures Lane 1 of).
TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
Circle.

Run artifacts: `scripts/q_cocert.py` (the instrument: the banked JSONs
consumed verbatim + the implemented K-check + the R2/W2 layer),
`scripts/q_cocert_out.json` (all 106 cell records: check costs,
compression, bipartite witnesses, odd cycles, W2 statuses),
`Temp\opencode\cocert_main.log` (the full log, 2.3 s compute). NO LEAN
BUILD.
