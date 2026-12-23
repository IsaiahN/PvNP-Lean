# Loop settlement_dial_38: (2)→(3) and (2,1)→(3,1) ranks kernel-certified (mod-p minors + kernel vectors); denominators resolved; border ranks det 5 / perm 4 tight at (1)→(1,1) — discrepancy resolved, transfer still NOT instantiated

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_37 `13ee2ba4`, clean for our files.

DECIDES: (1) kernel certs for (2)→(3) 15/18 and
(2,1)→(3,1) 21/24; (2) denominator r resolution + ε-tensor
vs det-polynomial discrepancy; (3) transfer disposition.
HOURS: mod-p adjugate + kernel-vector certificates (§44);
generic-a denominator computations (python exact).
PRIOR: dial_37 (linear flattenings, tractable kernel ranks).

Opened quotes (fetched this room): Krishna–Makam
arXiv:1801.00496v1 — abstract: "The tensor rank and border
rank of the 3×3 determinant tensor is known to be 5 if
characteristic is not two"; §1: "Derksen and Makam show that
the border rank (and tensor rank) of det3 and per3 are 5 and
4 respectively" (char≠2); Prop 2.3: flattening φ with
rk(φ(S))≤r on rank-1 S ⇒ "brk(T) ≥ rk(φ(T))/r"; §5 symmetric
tensors sdet3/sper3 are different objects (brk≥14, Prop 5.1).

## 1. KERNEL CERTIFICATES: (2)→(3) 15/18, (2,1)→(3,1) 21/24 DONE

Lower bounds (mod-p adjugate over ZMod 10007, prime checked
in-room; minor = greedy echelon rows/cols recomputed):
- (2)→(3) det: `certMod_fl23_det` 15×15 minor, d=1749≠0 mod p.
- (2)→(3) perm: `certMod_fl23_perm` 18×18, d=6289.
- (2,1)→(3,1) det: `certMod_fl2131_det` 21×21, d=1821.
- (2,1)→(3,1) perm: `certMod_fl2131_perm` 24×24, d=8980.
All DISCHARGED by `decide`. Implication recorded: A·Adj=dI in
ZMod p with d≠0 ⇒ det(A)≠0 in ZMod p ⇒ det≠0 over ℚ for the
integer minor ⇒ rank ≥ minor size. (No ℤ det function is
banked; cert identity is the banked evidence.)
Upper bounds (det cases, rank < cols): three independent
integer kernel vectors each — `kern_fl23_det_{0,1,2}` +
`kernIndep_fl23_det` (3×3 adjugate), `kern_fl2131_det_{0,1,2}`
+ `kernIndep_fl2131_det`, all DISCHARGED (`matVecZ M v = 0`
over ℤ-scaled matrices): rank ≤ 18−3=15, ≤ 24−3=21.
Perm cases full column rank ⇒ two-sided complete.
Certified ranks now kernel-grade at ALL tested flattenings
except (2)→(2,1) 18=18 and (2,1)→(2,2) 18=18 (python-exact,
recorded; 18-col/row minors not certed this round).

## 2. DENOMINATORS RESOLVED + DISCREPANCY RESOLVED

Objects: our flattenings act on ε (det₃ tensor) and perm₃
tensor in (ℂ³)^{⊗3} (§41 tensor entries) — NOT the det
polynomial in 9 variables (symmetric tensor sdet₃,
Krishna–Makam §5, brk≥14 there). Literature (quoted above):
brk(det₃ tensor)=5, brk(per₃ tensor)=4 (char≠2). The brief's
"det3 (=3)" premise was incorrect for the tensor object;
dial_37 discrepancy closed in favour of the computed bounds.
Denominator r_α = max rank of F on simple tensors
F_{a⊗b⊗c} image = Im(Pieri-by-a)⊗c, so
r = max_a rank(Pieri-by-a S_α→S_{α'}). Computed (python
exact): basis-a vs generic-a (4 vectors incl. (1,2,4),
(2,−1,3)) agree at every α: values 2,3,5,6,3,1,5,8 for
α=(1)/(1,1), (1)/(2), (2)/(2,1), (2)/(3), (1,1)/(2,1),
(1,1)/(1,1,1), (2,1)/(2,2), (2,1)/(3,1). Exact caps:
r≤dim S_α gives r=3,6,3,1,8 exact where basis/generic
achieves cap; (1)→(1,1): r=2 exact (image ⊆ a∧V, dim≤2,
achieved); (2)→(2,1),(2,1)→(2,2): r=5 at all tested points,
cap 6 — recorded r≤6 conservative (bounds below use 6;
with r=5 they'd be 4, unclaimed).
Border bounds brk ≥ ⌈rank/r⌉ (Krishna–Makam Prop 2.3 form):
det: (1,1) ⌈9/2⌉=**5 tight**, (2) ⌈8/3⌉=3, (2)(3) ⌈15/6⌉=3,
(3,1) ⌈21/8⌉=3, (2,1) ⌈18/6⌉=3, (2,2) ⌈18/6⌉=3, (111) 3.
perm: (1,1) ⌈8/2⌉=**4 tight**, (2) 3, (3) ⌈18/6⌉=3,
(3,1) ⌈24/8⌉=3, others 3. Best certified: det≥5, perm≥4 —
matching literature values exactly; border-rank gap
det(5) > perm(4) at n=3 is literature-known (quoted), our
kernel ranks independently certify the lower-bound halves.

## 3. TRANSFER: border-rank gap ≠ multiplicity gap — NOT instantiated

Certified border-rank separation (det 5 vs perm 4) is a GCT
data point upgrading evidence grade for `gap_exists`
(§36/40), but no opened theorem converts border-rank or
flattening-rank gaps into border-multiplicity gaps
multPerm>multDet. `MissingLemma_FlatteningTransferHyp.transfer`
(§41) stays named uninhabited; hexagon six-against-five
claim: λ still unidentified in opened text ⇒ stays
UNVERIFIED (dial_32/33 provenance). Degree ≥2 symmetric
rectangular values still missing. No new named fields.

## DOPPLER

Cluster: large-flattening certs. N_before 3 (15/18,21/24
kernel?; r exact?; det=3 premise?); N_after 3 (mod-p+kernel
certs done; r resolved w/ caps; premise refuted by quoted
literature brk det=5). zoom +1 (prime-modulus level);
error_named yes (premise correction recorded). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §44 append. Attempts: (1) generated
  `List (List ZMod 10007)` missing parens (type mismatch ×8)
  fixed globally; final EXIT=0.
- Axioms: all `#print axioms` (207 incl. twelve new §44
  prints) subsets of trio or none (`kern_*` propext only);
  `sorryAx` none; source grep `sorry|admit` no hits.
- HEAD at start `13ee2ba4` (dial_37); our files only.
- Numerics: denominators/minors/kernel vectors exact-fraction
  python & mod-10007 linear algebra (scratch, uncommitted);
  kernel `decide` certificates decisive for §1 claims
  ((2)→(2,1),(2,1)→(2,2) remain python-only, labelled).
