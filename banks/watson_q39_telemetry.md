# Q39 — THE SUPPLY INSTRUMENT QUESTION (the certificate lane's second job;
# the gate keying DECLARED per Run 884: does mu_C_cert track the supply?)

Written 2026-12-08. Subagent pass, Python only, over the held banked data + the
banked instruments verbatim. NO LEAN BUILD. NO P=NP OR P!=NP CLAIM — the
telemetry is about the TOYS' readings (the decode algebra's own strings,
widths 6..17, 2-variable circuits, k ≤ 14 packings); the filters remain
filters. This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main
session stamps).

Bank list: `scripts/q39_telemetry.py` -> `scripts/q39_telemetry_out.json`, log
`Temp\opencode\q39_telemetry_py.log` (compute **~45 s**, all 2^n cuts
enumerated per cell — 88 packing-geometry cells + 18 Q47 re-computations + the
Run-875 anchors, exact, no fallback), and this file. Consumed VERBATIM: the
harness halves `flattening_rank_f2` / `component_sqrt_wires` IMPORTED from
`scripts/q16_muc_emissions.py` (Run 874 chain -> Run 872d instrument + Run 866
harness); `cert_comm_rank_all_cuts` / `cert_lane` transcribed VERBATIM from
`scripts/q25_muc340.py` (the banked Q25 certificate-lane probe) with ONE
declared edit — cert_atoms' `k == s+1 = 9` assert NOT carried (the grid's
packing size k varies = the supply m; the P2p pairwise-disjoint check IS
carried, re-asserted per cell). The receipts: `q35_curve_out.json` (the
exhaustive curve + 88 carrier profiles with the optimal-packing families,
widths 6..17), `q47_codesign_out.json` (the 18-arrangement space, exact nu),
`q25_muc340_out.json` (Run 875's banked readings).

---

## The header

```
DECIDES:      if mu_C_cert rises with the supply m (k(n)), the certificate-
              lane readings become SUPPLY TELEMETRY — the deficit observable
              WITHOUT SEARCH; if not, the supply is enumerable/searched only.
              MEASURED over the FULL AVAILABLE GRID: 88 packing-geometry
              cells across TWELVE windows (n = 6..17, every window's
              k-carrier included) + the 18-arrangement Q47 space (18/18
              agreement) + the 5 banked Run-875 emission readings.  THE LAW
              (0 violations over 106 full-cut enumerations):
              mu_C_cert = m + Σ_j(√|a_j| − 1) + log2(H+2), rank_cert = H+2 —
              the reading is an EXACT FUNCTION of the supply geometry, rises
              with m along every fixed atom-shape, and the per-window maxima
              READ k(n) = 3,5,7,8,7,9,10,11,12,12,14,14 across all 12
              windows INCLUDING the n=10 dip (Pearson r = 0.9932, Spearman
              rho = 0.9965).  BUT the reading is SHAPE-RELATIVE, not a
              supply gauge: 31 strict supply-order inversions within the
              packing grid (max 1.565: m=9/H=3 reads 12.564569 > m=10/H=0
              reads 11.000), per-supply spreads up to 2.565 at fixed m, and
              the emitted one-hot certificates (9 singletons) read
              FORM-CONSTANT 10.000000 at carrier supplies 10 AND 13
              (supply-blind; the full grid degrades to 115 inversions, max
              5.565).  VERDICT: (c) PARTIAL — the regime is the CERTIFICATE
              SHAPE (the atom-size multiset), not the window and not the
              carrier class: a live, no-search BRACKET at maximal
              certificates (m ∈ [mu − 3.565, mu − 1]; d_decl ∈ [18 − mu,
              20.565 − mu], a 2.565-wide window at the declared gate keying
              2s+1 = 17), search-pinned in general; the maximality itself is
              search-certified.
HOURS:        one session, Python only (~45 s compute; the instrument +
              analysis + bank; no builds).
PRIOR CASE:   Run 884 (the gate keying DECLARED: the demand 2s+1; the
              literal/sharp forms the corollary columns); Run 883 / Q35
              (k(n) EXACT at 12 widths, the contrastive bound, the
              contrastive cap maxI(n) <= n−2); Run 879c / Q47 (the
              18-arrangement space, exact nu, the structural certificate
              nu = s1 + H); Run 875 / Q25 (the 340-emission two-lane
              measurement: the certified measure CARRIER-DETERMINED and
              CERTIFICATE-BLIND; the certificate lane's first above-floor
              reading comm_rank_cert 5, mu_C_cert 12.564569 > s+1 = 9,
              honestly scoped — no size-bound theorem at the certificate
              lane; mu_C_cert ARRANGEMENT-SENSITIVE within merge tie
              classes, spread up to 0.505); Run 877 / Q34 (m = 9 exact, the
              keying-invariant hypergraph); Run 879b (the N17 lift probe);
              Run 866 (the mu_C semantics) + the Run 868 RULING (comm_rank
              = the UNCONSTRAINED max over ALL cuts).
ANALOGUE:     the gauge on the supply pipe.  Q25 installed the gauge on the
              CERTIFICATE (it prices the carried certificate's own geometry,
              and read 10–12.6 where the certificate's point mass is 9).
              Q39 asks whether the same gauge reads the PIPE (the carrier's
              supply m).  Answer: the gauge is bolted to the certificate's
              SHAPE — bolt it to the pipe's own maximal packing (the supply
              geometry itself) and it reads the pipe to within a 2.565-wide
              window and reproduces the k(n) curve's every rise and dip;
              bolt it to a non-maximal certificate (the one-hot emissions)
              and it reads the badge, not the pipe — 10.000 regardless of
              whether the pipe supplies 10 or 13.
LIMIT:        toy scale (n <= 17; every cell the decode algebra's own
              strings through the banked f); the certificate lane has NO
              size-bound theorem (Q25's open LIMIT — unchanged; the bracket
              is a MEASURED law at the certificate lane, not a certified
              bound); the window maxima are over the PROFILED cells (the
              exact stage's carriers, the k-carrier included at every
              width — not the full census; the k numbers themselves are
              Q35's exhaustive, banked EXACT); the bracket's width is the
              MEASURED mu − m range at toy scale (H <= 3, two-sets — the
              width is shape-class-relative, not universal); the one-hot
              lane's position-invariance is carried from Q25 (verified there
              by full enumeration; the singleton-atom readings re-anchor
              here at both n = 15 and 16).
```

---

# PART I — THE MEASUREMENT'S DEFINITION (exact, before any value)

**The question's two objects.** For a carrier z at width n: the SUPPLY
m = nu(z) — the exact maximal disjoint packing of z's own hypergraph (banked
EXACT per cell: Q34's tau/nu instrument, doubly computed DP+DFS, the
structural certificate nu = s1 + H asserted per carrier). The certificate-
lane READING mu_C_cert — the Q25 probe's assembly on a set of packing atoms
{a_j}: wires = the atom position sets, comm_rank_cert = the UNCONSTRAINED max
over ALL 2^n cuts of the F2 flattening rank (VERBATIM harness, every cut
enumerated), corr = the component sqrt-sum (VERBATIM), mu_C_cert =
log2(max(rank,1)) + corr.

**The two certificate geometries measured (the regime's axes).**

1. **The MAXIMAL-PACKING geometry** (Lanes B/C): the arrangement's OWN
   certificate = its optimal packing family — every realized singleton +
   the maximal disjoint multi-mask harvest (the banked
   `singleton_positions` + `harvest_family`; the structural certificate's
   family, so its size IS the supply: k = m).  Here k = m and the reading
   prices the supply geometry itself.
2. **The CARRIED-certificate geometry** (Lane A): the emission's gamma as
   carried (Run 875): the one-hot form's 9 single-flip singletons (k = 9 =
   s+1, NON-maximal at carriers supplying 10 or 13) and the pack1 form's 9
   atoms (which ARE a maximal packing of the walls carrier).

**The gate keying (Run 884, quoted per the frozen discipline).** The demand
**2s+1 DECLARED** = 17 at the s = 8 regime; the sharp corollary **s+2** = 10;
the literal floor s+1 = 9.  Every deficit column below is quoted at BOTH
keyings: d_decl = 17 − m, d_sharp = 10 − m (the toy-regime keying, the
banked profiles' own `deficit_declared_toy`/`deficit_sharp_toy` columns
reproduced verbatim).

**The frozen refuters.** (1) A CORRELATION CLAIMED FROM FEWER THAN THREE
WINDOWS IS NOT A TRACKING RESULT; the fit needs the full available grid —
discharged: the grid spans TWELVE windows. (2) The gate keying quoted
everywhere. (3) The law refuter (this pass, pre-registered in the
instrument): if the reading is supply telemetry it must be a function of
the supply geometry — the computed law and rank form are ASSERTED per cell.

---

# PART II — THE ANCHORS (the banked readings reproduced before any new number)

- **pack1** (Run 875's banked 12.564569): recomputed from the banked atoms —
  uncon = 5, corr = 10.242641, mu_C_cert = **12.564569**, the rank histogram
  VERBATIM ({1: 32, 2: 8,352, 3: 24,768, 4: 24,448, 5: 7,936}).
- **onehot_n16 / onehot_n15** (banked 10.000000): recomputed — uncon = 2,
  corr = 9.000000, mu_C_cert = **10.000000**, both widths.
- **The supply anchors** (banked exact nu, Q47 == Q35 asserted per carrier):
  `1011100111010011` m = 9; `1101110001010011` m = 13;
  `1101011100010011` m = 13; `1101101000010011` m = 10;
  `110111000100110` m = 10.
- **Q47/q35 double computation: 18/18 agree** — the same carrier profiled by
  the two independent instruments (nu, s1, H asserted equal; the mu_C_cert
  readings equal to 1e-9 on every shared carrier).

---

# PART III — THE LAW (the fresh named object)

Over ALL 88 packing-geometry cells + the 18 Q47 re-computations (106 full
2^n-cut enumerations, widths 6..17, atoms from 2 singletons to 13
singletons + 3 two-sets):

> **mu_C_cert = m + Σ_j (√|a_j| − 1) + log2(H + 2)**  and  **rank_cert = H + 2** (at s1 ≥ 2)

**0 violations.** The mechanism (read off the enumeration, then asserted):
the argmax cut splits every multi-atom (one position A-side, the rest
B-side — a distinct unit row per multi-atom, distinct rows AND columns),
puts singletons on both sides (the b0-row from the A-singletons, the a0-row
from the B-singletons), and the singleton columns never collide with the
multi-atom columns (the packing is disjoint). With the harvest all two-sets
(the measured case at every H ≤ 3 cell):

| H | Σ(√|a|−1) | log2(H+2) | mu_C_cert − m (δ) |
|---|---|---|---|
| 0 | 0 | 1.000000 | **1.000000** |
| 1 | 0.414214 | 1.584963 | **1.999176** |
| 2 | 0.828427 | 2.000000 | **2.828427** |
| 3 | 1.242641 | 2.321928 | **3.564569** |

δ is strictly increasing in H — so the reading rises with m along any fixed
shape AND with the shape's harvest richness at fixed m. It is the δ-SPREAD
that makes the reading shape-relative (Part V).

---

# PART IV — THE GRID (the full available cells)

## §1 The window-level telemetry (k(n) against the reading, 12 windows)

Per window: the banked EXACT k(n) (Q35's exhaustive curve, reproduced
asserted per width) against the MAXIMAL reading over the window's profiled
cells (the k-carrier is profiled at every width):

| n | k(n) (banked exact) | max mu_C_cert | argmax (m, H) | the k-carrier's own reading |
|---|---|---|---|---|
| 6 | 3 | 4.000000 | `100000` (3, 0) | 4.000000 |
| 7 | 5 | 6.000000 | `1010010` (5, 0) | 6.000000 |
| 8 | 7 | 8.999176 | `10101000` (7, 1) | 8.999176 |
| 9 | 8 | 9.999176 | `111100000` (8, 1) | 9.999176 |
| 10 | 7 | **8.999176** | `1011001100` (7, 1) | 8.999176 |
| 11 | 9 | 10.999176 | `10110100000` (9, 1) | 10.999176 |
| 12 | 10 | 12.828427 | `101010101000` (10, 2) | 12.828427 |
| 13 | 11 | 13.828427 | `1010111100000` (11, 2) | 13.828427 |
| 14 | 12 | 14.828427 | `11111110000000` (12, 2) | 14.828427 |
| 15 | 12 | 13.999176 | `110100111010010` (12, 1) | 13.999176 |
| 16 | 14 | 15.999176 | `1101001111100010` (14, 1) | 15.999176 |
| 17 | 14 | **17.564569** | `10101010111100000` (14, 3) | 15.999176 |

**The tracking: Pearson r = 0.9932, Spearman rho = 0.9965 over the 12
windows. THE DIP IS SEEN: k(10) = 7 < k(9) = 8 and max-mu(10) = 8.999176 <
max-mu(9) = 9.999176 — the supply curve's one non-monotonicity reproduces in
the telemetry.** The rises map one-to-one (every k-rise is a max-mu-rise).
Two shape wobbles at TIED k: max-mu(15) = 13.999 < max-mu(14) = 14.828 at
k = 12 = 12 (the H-shape of the profiled richest carriers moved from H = 2
to H = 1), and max-mu(17) = 17.565 > max-mu(16) = 15.999 at k = 14 = 14 (the
17-bit census contains an m = 14, H = 3 carrier — the reading is maximal
AND shape driven, so the tied-k windows separate).

## §2 The cell-level grid (88 packing-geometry cells)

**Pearson r = 0.988514, Spearman rho = 0.995295; 31 strict supply-order
inversions (max magnitude 1.564569); mu_C_cert − m ∈ [1.000000, 3.564569].**
Per-supply reading envelope (min .. max over the cells at that supply):

| m | cells' mu_C_cert (min .. max) | spread |
|---|---|---|
| 2 | 3.000000 .. 3.000000 | — |
| 3 | 4.000000 .. 4.000000 | — |
| 5 | 6.000000 .. 6.999176 | 0.999 |
| 6 | 7.000000 .. 7.000000 | — |
| 7 | 8.000000 .. 8.999176 | 0.999 |
| 8 | 9.999176 .. 10.828427 | 0.829 |
| 9 | 10.999176 .. 12.564569 | 1.565 |
| 10 | 11.000000 .. 13.564569 | **2.565** |
| 11 | 13.828427 .. 13.828427 | — |
| 12 | 13.999176 .. 15.564569 | 1.565 |
| 13 | 14.000000 .. 15.828427 | 1.828 |
| 14 | 15.999176 .. 17.564569 | 1.565 |

The named worst inversion: `111001100100110` (n = 15, m = 9, H = 3) reads
**12.564569** while `10111011100100` (n = 14, m = 10, H = 0) reads **11.000**
— the LOWER-supply carrier reads 1.565 HIGHER (the H = 3 harvest's δ against
the pure-singleton law m + 1). Every H = 0 cell reads EXACTLY m + 1 (39
cells: 3.0, 4.0, 6.0, 7.0, 8.0, 11.0, 14.0 — the one-hot law mu = k + 1
realized at k = m).

## §3 The Q47 18-arrangement space (the co-design lane)

All 18 arrangements computed on their OWN banked optimal-packing atoms;
18/18 agree with the q35 grid readings; the per-tie-set table (supply in
brackets, reading after each):

| tie set | cells | arrangements: m -> mu_C_cert |
|---|---|---|
| TS1 | 5 | **10 -> 11.999176**, **9 -> 12.564569**, 10 -> 13.564569, 10 -> 11.999176 |
| TS2 | 85 | **13 -> 14.999176**, **12 -> 15.564569** |
| TS3 | 85 | **13 -> 15.828427**, 13 -> 14.999176, 12 -> 14.828427 |
| TS4 (the walls class) | 85 | 9 -> 12.564569, 9 -> 12.564569, 9 -> 12.564569 |
| TS5, TS6 (the lean classes) | 10 + 10 | 8 -> 10.828427 (all six) |

**Within-tie-set reordering, measured:** TS1's m = 9 min-tie reads
12.564569 > its m = 10 min-tie's 11.999176; TS2's m = 12 reads 15.564569 >
its m = 13 pick's 14.999176. The reading does NOT order the supply even
INSIDE one carrier class at one window — Q25's arrangement-sensitivity
finding (the carrier lane's within-class spread ≤ 0.505) is here the
certificate lane's SHAPE sensitivity, of width up to 1.565 across shapes at
adjacent supply. The walls class reads 12.564569 IDENTICALLY at all three
tied arrangements (same shape 6 singletons + 3 two-sets — the class's
plateau extends to the reading), and the lean classes read 10.828427
identically (6 + 2 two-sets).

## §4 Lane A — the Run-875 emission readings against the supply

| carrier | form | mu_C_cert (banked Run 875) | m (banked exact) | d_decl | d_sharp |
|---|---|---|---|---|---|
| `1011100111010011` | pack1 | **12.564569** | 9 | 8 | 1 |
| `1101110001010011` | one-hot | **10.000000** | **13** | 4 | −3 |
| `1101011100010011` | one-hot | **10.000000** | **13** | 4 | −3 |
| `1101101000010011` | one-hot | **10.000000** | 10 | 7 | 0 |
| `110111000100110` | one-hot | **10.000000** | 10 | 7 | 0 |

**THE EMISSION LANE IS SUPPLY-BLIND: the one-hot form reads 10.000000
IDENTICALLY at carrier supplies 10 AND 13** (9 singleton atoms -> the
singleton collapse caps rank at 2, corr = 9 = k: the reading prices the
CARRIED certificate's own mass k + 1 = (s+1) + 1, not the carrier's
supply). And the CROSS-FORM inversion is strict: pack1 at m = 9 reads
12.564569 > one-hot at m = 13 reads 10.000000 — reading order DISAGREES
with supply order across the forms the certificate lane actually carries.

**The coherence datum:** the pack1 emission's certificate IS a maximal
packing of its carrier — and its banked reading 12.564569 EQUALS the
arrangement-lane reading of the same carrier on the grid (the walls class's
12.564569; the max-packing is not unique, its SIZE is — Q34's own line —
and the reading depends only on the shape). Where the carried certificate
is maximal, the emission lane and the supply geometry coincide and the
reading is telemetry. Where it is not (the one-hot lane, 9 structures
carried where the carrier supplies 10 or 13), the reading under-reads by
exactly the uncarried structures' worth and is blind to m.

---

# PART V — THE TRACKING VERDICT

**(c) PARTIAL — the regime is the CERTIFICATE SHAPE, not the window and not
the carrier class.**

1. **The reading IS a live function of the supply geometry** — the exact law
   mu_C_cert = m + Σ(√|a_j| − 1) + log2(H + 2), rank_cert = H + 2, **0
   violations over 106 full-enumeration computations**. Along any fixed
   atom-shape the reading rises unit-for-unit with m; the per-window maxima
   reproduce the supply curve k(n) across TWELVE windows including its one
   dip (rho = 0.9965, r = 0.9932). The three-window floor of the frozen
   refuter is exceeded fourfold.
2. **The reading is NOT a supply gauge** — it is shape-relative. 31 strict
   supply-order inversions within the packing grid (max 1.565), spreads up
   to 2.565 at FIXED m (the m = 10 cells read 11.000 to 13.565), and
   within-tie-set reorderings (TS1: m = 9 reads above m = 10; TS2: m = 12
   reads above m = 13). mu_C_cert orders (m, shape) pairs
   lexicographically-ish, not m alone.
3. **The emitted one-hot certificates are SUPPLY-BLIND** — form-constant
   10.000000 at supplies 10 and 13, and inverted against pack1's 12.564569
   at supply 9. On the certificate lane's actual traffic (the emissions),
   the full grid's tracking degrades (92 cells: r = 0.9708, rho = 0.9723,
   115 inversions, max 5.565 — the one-hot cell at m = 13 reading 10.000
   against the m = 12/H = 3 arrangement reading 15.565).
4. **What observability this buys the supply line (the honest ledger).**
   - AT MAXIMAL CERTIFICATES (the supply geometry itself): a **NO-SEARCH
     BRACKET** — mu − m ∈ [1.000, 3.565] measured, so **m ∈ [mu − 3.565,
     mu − 1]** and, at the gate keying 2s+1 = 17, **d_decl ∈ [18 − mu,
     20.565 − mu]** (2.565-wide; the sharp corollary d_sharp ∈ [11 − mu,
     13.565 − mu]). Verified inside at the named cells: the walls carrier
     (mu = 12.564569 -> d_decl ∈ [5.435, 8.000], banked 8), the TS2 pick
     (mu = 14.999176 -> [3.001, 5.565], banked 4), the n = 16 window
     ceiling (mu = 15.999176 -> [2.001, 4.565], banked 3). Verified
     OUTSIDE for the one-hot emission at m = 13: the bracket would demand
     d_decl ≥ 8.000, banked 4 — the regime boundary demonstrated
     numerically.
   - The bracket is NEVER an exact reading (the δ-spread), and knowing a
     certificate is maximal is itself search-certified (the hypergraph).
   - FOR ARBITRARY CARRIED CERTIFICATES: the reading says NOTHING about m —
     it prices the certificate's own mass (k + log2(H+2) + Σ(√|a|−1)); the
     supply stays SEARCH-ONLY there.
   - AT THE WINDOW LEVEL: the maxima of the reading over a carrier set
     track k(n) tightly — but the maxima require the carrier set, i.e. the
     search.

**One sentence:** *the certificate-lane reading is an exact, violation-free
function of the supply geometry — it climbs unit-for-unit with m along
every fixed atom-shape and its per-window maxima reproduce k(n) = 3, 5, 7,
8, 7, 9, 10, 11, 12, 12, 14, 14 across twelve windows including the n = 10
dip — but it is bolted to the certificate's SHAPE, not to the supply alone:
it reorders across shapes (31 inversions, max 1.565), it reads
form-constant 10.000 on the one-hot emissions whatever the carrier
supplies, and it brackets the supply to a 2.565-wide no-search window only
at maximal certificates — so the supply line gains a live REGIME-BOUND
instrument, and stays search-pinned in general.*

---

# PART VI — THE REFUTERS AND THE HONEST BOUNDARY

**The refuters.**

1. **The frozen refuter (as posed — HONORED, discharged).** "A correlation
   claimed from fewer than three windows is not a tracking result; the fit
   needs the full available grid." The fit ran on 88 + 4 cells across TWELVE
   windows (n = 6..17), every window's k-carrier included; the Q47
   18-arrangement space computed in full (18/18 cross-instrument
   agreement); the 5 banked Run-875 readings anchored (all reproduced
   verbatim, the pack1 histogram byte-identical).
2. **The gate-keying refuter (Run 884 — HONORED).** Every deficit column
   quoted at the DECLARED demand 2s+1 = 17; the sharp s+2 = 10 columns
   carried alongside at every cell; the literal floor s+1 = 9 named.
3. **The law refuter (pre-registered this pass — QUIET).** The law
   mu_C_cert = m + Σ(√|a_j| − 1) + log2(H + 2) and rank_cert = H + 2 were
   ASSERTED per cell: 0 violations in 106 computations. A violation would
   have broken the telemetry's function-form — none fired.
4. **The maximality refuter (carried).** The banked structural certificate
   nu = s1 + H (asserted per profile by the banked instruments, 0
   violations there) is what makes the packing atoms' size equal the
   supply; the P2p disjointness re-asserted per cell here.

**The honest boundary.**

- **No size-bound theorem exists at the certificate lane** (Q25's open
  LIMIT, unchanged). The law and the bracket are MEASURED at toy scale —
  a banked regularity of the readings, not a certified bound; the δ-width
  (≤ 3.565 here) is the measured shape-class range (H ≤ 3, two-sets), not
  a universal constant, and a wider-harvest geometry would widen it.
- **The window maxima are over the PROFILED cells** (the exact stage's
  carriers — the k-carrier at every width), not the full 134,113-carrier
  census; the k(n) numbers themselves are Q35's exhaustive, banked EXACT,
  and are asserted per width here.
- **The scoping of the probe carries unchanged**: the harness MACHINERY
  (the collapse semantics) applied combinatorially to a non-circuit
  instance, outside the olean's certified model — values cited-not-claimed.
- **No P=NP OR P!=NP CLAIM anywhere** — the telemetry is about the TOYS'
  readings; the filters remain filters. The supply's search-only status at
  the emission lane is a statement about the toy's certificate lane, not
  about verification complexity at any real scale.
- **Reversal surface.** The PARTIAL verdict reverses to TRACKING-YES if a
  certificate-lane convention (the open registration object) certifies a
  size bound under which the δ-spread collapses (e.g. a convention that
  prices the harvest term exactly); it reverses to TRACKING-NO if a
  measured cell violates the law (the refuter's object) or if a carried
  certificate is shown to read above the maximal-packing reading of its
  own carrier. The data is banked either way; every reading is a
  deterministic full-cut recomputation from banked strings/positions — no
  sampling, no fallback.

Prior cases: Run 884 (the gate keying), Run 883 (the supply curve + the
contrastive cap), Run 879c (the co-design space), Run 875 (the two-lane
340-emission measurement + the certificate lane's first above-floor
reading), Run 877 (the walls number exact), Run 879b (the lift probe),
Run 866/868 (the semantics + the ruling). This file adds the supply
instrument's answer: the reading tracks the supply geometry EXACTLY, the
window telemetry tracks k(n), and the tracking regime is the certificate's
shape — the deficit bracketable without search at maximal certificates
only. TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
Circle.

Run artifacts: `scripts/q39_telemetry.py` (the instrument: the banked chain
imported verbatim + the Q39 grid/lane layers),
`scripts/q39_telemetry_out.json` (all cells, both stat sets, the window
table, the bracket, the verdict),
`Temp\opencode\q39_telemetry_py.log` (the full log, ~45 s compute). NO LEAN
BUILD.
