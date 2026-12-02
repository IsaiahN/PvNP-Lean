# Web-satellites summary — curation pass 2 (1 Dec 2026)

Source: `THEOREM_CLASS_CENSUS.md` (5130 lines, 725 imported closures + this program's
own automation-run receipts). Filter: **only entries the census marks proven /
verified / certified / kernel-certified**. Conditional entries (the bound holds only
under an unproved premise — "unless P=NP", "under a PRG", "under S^1_2 assumptions",
"iff P ≠ NP") carry `conditional: true` and are never counted as unconditional pins.
Full list: `record/data/web_satellites.json`.

## Counts per category

| category | proven satellites | conditional (flagged) | census keyword hits (run 253 scan) |
|---|---:|---:|---:|
| class-membership | 37 | 6 | 125 |
| structural-invariants | 19 | 2 | 23 |
| duality-structure | 17 | 7 | 145 |
| entropy/information | 14 | 3 | 10 |
| volume/counting-bounds | 11 | 0 | 29 |
| circuit-lower-bounds | 12 | 3 | 23 |
| inapproximability | 10 | 5 | 6 |
| coding | 3 | 1 | 0 |
| **total** | **123** | **27** | **361** |

Note: the 361 keyword hits (run 253's first pass) are *mentions*; the 123 satellites are
*proven theorems with constraint content*. Duality leads the keyword scan (145) but only
17 entries survive the proven filter — most duality-shaped census text is metaphor or
conditional frontier material. Class-membership converts best (37 of 125 hits are
proven class facts). "Coding" registered 0 keyword hits in the scan but carries 3
proven satellites (LTC, polar, LDPC).

## The 10 strongest satellites overall

(exact, kernel- or theorem-certified, with direct shape-constraint power on the toy's
objects — bit-strings, DNF terms, cube covers, circuits)

1. **`vo-006-min-dnf-sat8-exact-6`** — minimum DNF size for SAT_8 is **exactly 6**,
   certified from both sides (WITNESS s=1..5, COLLAPSE s=6; kernel receipts
   `receipt_rung5` + `receipt_collapse8`). Volume.
2. **`vo-007-min-dnf-sat10-exact-13`** — minimum DNF size for SAT_10 is **exactly 13**,
   both sides (s=12 WITNESS at the 90-point set; independently re-derived 13-term DNF).
   Volume.
3. **`inv-013-canonical-antichecker`** — for every k, every 1-term DNF pattern of length
   k+4 errs on one of three canonical points; proven by case analysis, no enumeration.
   Invariant.
4. **`inv-014-load-bound-mass`** — per-term load ≤ 2 (scan-certified) × 12 terms = 24
   < 25 total weight ⇒ no 12-term DNF correct on A12w (`no_correct_12_dnf`; first
   fractional-regime receipt, ν* = 12.5). Invariant.
5. **`du-012-rung2-dual-certificate`** — weak-duality dual certificates at every rung:
   M = 1, mass s+1 > s; the geometry (a cube covering two ON points contains an OFF
   point) is the cube-cover constraint the web can re-spend. Duality.
6. **`ci-001-nexp-not-acc0`** — NEXP ⊄ ACC0: the one realized non-relativizing circuit
   lower bound (Williams). Circuit.
7. **`vo-001-shannon-lupanov`** — (1+o(1))·2^n/n circuit size both sides: the classic
   circuit-side volume bound, the sphere-bound's cousin (non-explicit). Volume.
8. **`du-008-cook-reckhow-iff`** — p-bounded TAUT system exists ⟺ NP = coNP; the exact
   top rung of the certificate-wall ladder. Duality.
9. **`cl-025-feder-vardi-dichotomy`** — complete unconditional dichotomy: every
   finite-domain CSP is in P or NP-complete (Bulatov/Zhuk) — a full per-parameter-class
   classification the web's class tier can emulate. Class.
10. **`en-001-hirahara-nanashima-ellgap`** — the ℓ^{1−o(1)} vs O(ℓ) ell-gap DEFINED and
    characterized iff-style (Pessiland ⟺ hard within ℓ^{1−o(1)}; no-OWF ⟺ easy within
    O(ℓ)); the gap is open but the characterization is proven. Entropy.

Honorable mention: `inv-012-packing-alpha-invariant` (α ≥ s+1 of the co-coverability
hypergraph — the induction candidate), `ci-004-mishra-santhanam-4n` (4n−O(log n)
explicit over B2), `du-013-fractional-dual-transition` (integral→fractional duals at
s=12, ν* = 12.5 > 12).

## Thin categories (known gaps)

- **coding — 3 satellites (thinnest).** 0 keyword hits in the scan; only the explicit
  LTC (c^3-LTC), polar codes and the conditional LDPC ML-decoding result carry
  constraint content. Gap: no coding-bound satellite with a quantitative
  rate/distance/query tradeoff usable as a cube-cover constraint.
- **inapproximability — 10 satellites, 5 of them conditional.** Matches the scan's 6
  keyword hits. The proven entries are mostly algorithm upper bounds (0.87856, 3/2,
  2−1/m) rather than lower-bound-shaped constraints; the one unconditional hardness
  receipt (`ia-009-l0-np-hard`) is the only clean lower-shaped pin.
- **entropy/information — 14 satellites but only ~7 are domain-clean.** The strongest
  entries (TR26-052 ell-gap, DP thresholds, distribution testing, StreamingCycles) are
  adjacent to, not equal to, the toy's ell-vs-O(ℓ) shape; the census itself flags the
  shape mismatches.
- **duality — many hits, few unconditional theorems.** 7 of 17 duality satellites are
  conditional; the unconditional core (Lipton-Young, Cor 61/62 refutation,
  Cook-Reckhow iff, KPT, Jerabek/Krajicek) is concentrated and small.
- **volume/counting — no conditionals, but the explicit-function side is empty.** All
  counting volume bounds (Shannon/Lupanov) are non-explicit; the only explicit exact
  entries are this program's own toy receipts and the n=4 circuit catalogs.

## Honesty ledger

- No entry invented: every statement is compressed from census text with its
  `source_line`.
- 27 of 123 entries flagged `conditional: true` — none counted as unconditional pins.
- Toy receipts (runs 177–211: `vo-005`..`vo-008`, `inv-012`..`inv-014`,
  `du-012`, `du-013`) are **this program's kernel-certified Lean receipts**, not
  literature imports — the census itself notes they "are not literature and do not
  enter the ledger" (L5127); they are listed here as satellites because they are
  proven and carry direct constraint content on DNF terms and cube covers.
- Attribution corrections recorded by the census are respected: antichecker = Lipton-Young
  (not Feige-Kilian), Levin domination = Levin 1986, FSS = Furst-Saxe-Sipser, AW
  barrier verified without any VP/VNP transfer claim.
- No P vs NP claim. Circle unchanged.
