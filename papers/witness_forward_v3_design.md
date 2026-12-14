# THE WITNESS-FORWARD V3 DESIGN PASS: THE RICHER GAMMA, THE EMBEDDING, AND ATTEMPT 3

```
DECIDES:      whether the RICHER GAMMA (the packing certificate form) plus the
              PRICED EMBEDDING option close the two Attempt-2 residues (the
              length-14 stability singleton and the (0,0) certificate-form gap)
              so that the 340/340 toy-coverage question is well-posed, and what
              each Attempt-3 outcome banks.
HOURS:        one design session, no builds. String/tree arithmetic over the
              banked census and the banked receipts only.
PRIOR CASE:   Run 865 (the first attempt); Run 872d (Attempt 2: the killing
              transfers, two residues named); Run 872e (N4: planted >= random,
              in-window instance engineering free); Run 872f (the tied-optimum
              census); Run 872g (VC-W3's coupling); Run 871b (the lift
              amendment, L6'); the record :23094 row.
ANALOGUE:     VC-W3's finding-hard / checking-easy / embedding-free asymmetry,
              read at the CERTIFICATE level.
LIMIT:        DESIGN ONLY. No yield column was measured in this pass: no
              f-table, no |I|, no min-hit, no packing search. The 340
              denominator is derived from banked receipts, not re-measured
              here. Toy scale only, at the corpus's own carrier and census.
              NO P=NP OR P!=NP CLAIM: the filters remain filters. The
              TETHER_VPVNP_TRANSFER_RECORD.md is NOT touched by this pass.
```

Scope line: this document is a design pass. It freezes no registration, fires no
instrument, and stamps no record row. It consolidates the banked design, states the
decisions, and specifies what a run would bank. A design is not a build and not a claim.

---

## 0. THE QUESTION, THE TWO RESIDUES, AND THE BANKED STATE

### 0.1 The question

Attempt 2 (Run 872d) landed the positive: the Q7-tight killing transfers to the merged
padding shapes, 255/255 merged w-diverse cells at min-hit 9, at every carrier. Two
residues were named, both precisely located:

1. **THE LENGTH-14 STABILITY SINGLETON**: 5 cells, all w=(1,1), one carrier
   (`11011100010011` = AND(OR(false,v0),v1)). Under the Run-865 instrument's
   carrier-length (nstar) keying, length 14 has exactly one distinct carrier. The
   stability clause treats semantically identical T's asymmetrically: the append of
   ¬false fits the window, while the append of ¬¬¬false exceeds it and merges to 14.
2. **THE (0,0) CERTIFICATE-FORM GAP**: 85 cells. The merged carrier
   `1011100111010011` = ¬(OR(false,OR(v0,v1))) is min-hit 9, so the killing structure is
   in the shape, but |I| = 6 < 9, so the one-hot emission rule cannot reach the mass
   threshold and the (0,0) witness value emits 0/85. The NO side holds; the
   certificate form is what fails to see it.

The design question, per Run 872g: instance sourcing is free (N4, Run 872e: plant the
toy's own (s+1)-separated structure, the floor follows by the mass lemma), so the
question is **purely certificate visibility**: in what representation can the emission
rule SEE the (0,0) killing that the one-hot form cannot, at zero bank cost?

### 0.2 The banked state (read before planning)

This workspace already carries the completed v3 design pass and Attempt 3, banked
2026-12-08 as `PvNP-Lean/banks/watson_v3_attempt3.md`, with artifacts
`wf_registration_v3.json`, `wf_attempt3_out.json`, `wf_attempt3_py.log`, and
`scripts/wf_v3_attempt.py` / `scripts/wf_v3_design.py`. The record row at
`TETHER_VPVNP_TRANSFER_RECORD.md` :23094 carries the same outcome. The banked result:

- **340/340 target coverage.** All 85 dark (0,0) cells emit at the C3b minimum carrier
  via the stage-1 packing form (6 one-hot singletons + 3 two-position reject points,
  9 pairwise-disjoint difference sets, k = 9 = s+1). All 255 Attempt-2 emissions
  reproduce verbatim. The family is witness-balanced, 85/85/85/85.
- **S1/S2/S4 clean.** S2 is exhaustive per distinct carrier, both directions.
- **The dual-keying clause fired at K2.** Length 15 has exactly one emitted carrier
  (the lifted stability singleton, 5 cells). Under the v3 registration's own binding
  (both keyings required) that is classified Trap B at the newly named step, with the
  O2P mechanism's non-firing stated alongside.

So this design pass does not have to guess: the coverage question is answered in the
bank, and the one open item is the K2 singleton. What follows states the design as
registered, the decisions it embodies, and how a fresh Attempt 3 (or its K2-fixed v4
successor) would be executed and banked. Where the banked run already decided a branch,
that is marked **[banked]**.

---

## 1. THE RICHER GAMMA

### 1.1 The substrate

The NO side of the z-spec is equivalent to the difference-set family
D(z) = {diff(y) : f_n(y) = 0, y != z} having transversal number tau >= 9 (lemma L0's
normal form; the budget instrument measures it exactly). `diff(y)` is the set of
positions where y differs from z. The one-hot certificate witnesses tau >= 9 with
9 singleton difference sets (y = z XOR e_i, distinct i). The general question is which
other poly-checkable witnesses of tau >= 9 exist and which E can build
deterministically.

### 1.2 The adopted form: the packing certificate (WD-2 / gamma-pack)

**Representation.** gamma = [y_1, ..., y_k], k >= 9, where each y_j is an n-bit string
with y_j != z and f_n(y_j) = 0 (a D-reject), and the difference sets are pairwise
disjoint:

```
diff(y_j) ∩ diff(y_i) = ∅   for every j != i.
```

The one-hot family is the special case y_j = z XOR e_{i_j}.

**The predicate P (the packing form, added to R.0.1).**

- (P1) the accept anchor: f_n(z) = 1, re-evaluated.
- (P2p) for each gamma point y_j: |y_j| = n, y_j != z, and f_n(y_j) = 0 (one carrier
  evaluation per point, the per-point refutation currency), and pairwise disjointness
  by O(k^2) integer mask comparisons (at k = 9, n = 16 that is 36 comparisons of
  16-bit masks).
- (P3) the mass threshold: k >= s(n) + 1 = 9.
- (P4) the pair witness: x = gamma[0], a D-reject, with f_n(x) != f_n(z) checked, not
  assumed.

P quantifies only over objects represented in (z, x, gamma, w). It never enumerates
certifiers, in either form.

**The declared lemma (L2-pack, with proof).** k D-rejects with pairwise disjoint
difference sets force every certifying cube to have at least k literals.
PROOF: a cube containing z is determined by its fixed-position set S (lemma L0); it
avoids y_j iff S meets diff(y_j); the k difference sets are pairwise disjoint and
non-empty, so S must contain at least k distinct positions. This is the mass lemma
L2's packing form, the one-hot directions generalized to private difference sets.
P invokes it as a theorem, never re-expands it.

### 1.3 The emission rule (the three branches)

E step 6 becomes:

1. **ONE-HOT** (verbatim v2): if |I| >= 9, x := z XOR e_{i_1}, gamma := the first 9
   one-hot points. The banked 255 emissions reproduce here cell for cell, carriers and
   certificates identical.
2. **THE PACKING BRANCH** (entered iff |I| < 9):
   - **STAGE 1 (the structured form).** Let C be the contrastive directions (the
     0-labeled single-flip positions, |C| = |I|) and R the remaining positions. The
     certificate's spine is the |C| singleton difference sets (forced). The remainder
     must come from rejects y with diff(y) ⊆ R. There are at most 2^|R| - 1 such
     strings, so E enumerates ALL of them exactly, reads their difference sets off the
     carrier table, and finds the maximum pairwise-disjoint sub-family by an exact
     subset-DP over 2^|R| states (deterministic: realized sets iterated in ascending
     mask order, the first maximizer taken). Emit iff |C| + g(R) >= 9.
   - **STAGE 2 (the generic harvest, declared fallback).** The lexicographically first
     9-packing over ALL D-rejects of z, by depth-first search in ascending string order
     with the free-position prune (after j sets with union U, prune unless
     |U| + (n - |U|) >= ... i.e. unless n - |U| >= 9 - j). Node budget 10^7 declared;
     exhaustion is recorded.
   Both stages are exact and deterministic at toy scale and emit the same kind of
   object, so P's checks are identical.
3. **THE CO-DESIGN CLAUSE** (entered iff the packing branch fails at the current
   arrangement; merge-branch cells only): walk all same-multiset semantically-equal
   trees with encoding <= 16 in (length, lexicographic) order, the C3b minimum first,
   and for each lift, recompute I, and apply branches 1 and 2. The first hosting
   arrangement is selected. If none hosts, the plain C3b minimum is kept and the cell
   is DARK, with the arrangement census recorded.

### 1.4 How it closes the two residues

**The (0,0) certificate-form gap (the 85 cells): CLOSED [banked].** At the C3b minimum
carrier `1011100111010011`, stage 1 finds 6 one-hot singletons (forced) plus 3
two-position D-reject points, giving 9 pairwise-disjoint difference sets:

| the 9 points | diff from z |
|---|---|
| `0011100111010011` | {0} |
| `1111100111010011` | {1} |
| `1011110111010011` | {4} |
| `1011101111010011` | {5} |
| `1011100111110011` | {10} |
| `1011100111010111` | {13} |
| `1010000111010011` | {3,4} |
| `1011100101010001` | {8,14} |
| `1011100111001011` | {11,12} |

Of the 3 two-position points, 2 are decodable-UNSAT (real formula rejects) and 1 is
F-class. The one-hot rule's inability was the **representation**, not the mathematics:
the killing was in the shape and the packing form sees it.

**The length-14 stability singleton (the 5 cells): CLOSED AS A FLAG SOURCE, RELOCATED
[banked].** The design adopts Run 871b's banked lift amendment: for 10 <= n* < 15,
pad to 15 (the corpus's own certified lift mechanism, value-invariant and
KILLS-verified for this parse). The 5 length-14 cells lift to `110111000100110` with
|I| = 9, min-hit 9, one-hot emission. R-L (the lift refuter) did not fire for those
cells. **But the lift RELOCATES the singleton rather than dissolving it**: under the
bound nstar keying (K2), length 15 then has exactly one emitted carrier. The design
pass's earlier claim that both keyings pass by construction was wrong: it counted
arrangements, while the falsifier letter counts emitted carriers. That correction is
banked in the v3 attempt. The K2 item is therefore NOT closed by the richer gamma; it
is a keying decision, addressed in 1.5 and section 4.

### 1.5 The keying decision

The dual-keying clause requires both:

- **K1**: per tested INPUT length (the falsifier letter's own reading: the census's
  tested phi widths, at least 2 distinct carriers per width).
- **K2**: per CARRIER length |z| (the Run-865 instrument's nstar reading, at least 2
  distinct carriers per emitted length).

The banked v3 bound both, and K2 fired at length 15. Three choices are declarable from
banked string arithmetic, and exactly one must be frozen before any run:

| choice | consequence | cost | verdict |
|---|---|---|---|
| bind both, lift to 15 | K2 fails at length 15 (1 carrier) | none | the banked v3; coverage 340/340 but the letter fires |
| bind both, lift to 16 | the family is length-degenerate at 16 with 5 carriers, K2 passes | R-L is LIVE on 25 lifted cells (5 stability + 20 lean) | the recommended structural fix if a clean K2 verdict is wanted |
| bind K1 only, keep K2 stated and flagged | K1 passes; the singleton is a flag, not a failure | none | the Attempt-2 status quo ante; honest but leaves the flag |

**Recommendation**: for the 340-coverage question as such, freeze the v3 registration
as banked (lift to 15) and report the coverage verdict and the K2 letter verdict
separately. If a clean SUCCESS verdict is the goal, freeze a v4 registration with the
single change LIFT_TO = 16. Do not mix the two in one registration: the K2 outcome is
then predetermined by the binding regardless of coverage, and conflating a letter
finding with a coverage finding is the exact error the letter-versus-mechanism
discipline exists to prevent.

### 1.6 The cost

- **Bank cost: ZERO at Layer L.** The packing rides in gamma: no carrier change, no
  language change, no spec change, no census change.
- **Construction-time cost**: stage 1 enumerates at most 2^|R| - 1 strings (at the
  (0,0) carrier, |R| = 10, so at most 1023) plus an exact subset-DP over 2^|R| states.
  Stage 2 is a budget-bounded exact DFS. The co-design walk is bounded by the tied
  arrangement count (2 to 4 fitting trees per merge class, receipt). All exact at toy
  scale; the scale generalization is declared open (the toy-to-real gap).
- **Check cost**: O(k^2 n) bit comparisons plus k carrier evaluations, no certifier
  enumeration. At k = 9, n = 16 that is 36 mask comparisons and 9 label checks.
- **The certificate bits**: k*n for the points (plus the x anchor), held apart from the
  ladder's action currency and never summed with it.

---

## 2. THE EMBEDDING OPTION

The coupling (Run 872g, Campaign VC document 2): VC-W3 is the embedded-certificate
construction, finding-hard, checking-easy, embedding-free, and it couples to the v3
design, priced before the freeze. N4 (Run 872e) supplies the cost side: in-window
instance engineering is free, because a planted (s+1)-separated packing carries its
hardness floor by the mass lemma, with no per-instance hardness check and no
density-regime routing.

### 2.1 The two routes

**E1, the gamma-embedded certificate (EXTEND the gamma).** The packing lives in gamma:
no carrier change, no language change, no spec change. Finding it is E's construction-
time exact search; checking it is P's O(k^2 n); embedding it is free (the gamma field
of the emission record). Coverage gain: the 85 dark (0,0) cells, if the packing exists
at the C3b minimum. Risk: R-G1 (the packing gap).

**E2, the arrangement co-design (EMBED the certificate at the carrier level).** The
encoding-sensitivity law (Run 865, replicated Run 872d) says the killing is a function
of the padding-shape arrangement, not of the semantics. The C3b rule fixes the
arrangement lexicographically among tied minimum trees, but ties exist: every merge
class carries 2 to 4 tied minimum-length arrangements. The co-design clause walks all
same-multiset, semantically equal trees with encoding <= 16 and selects the first
arrangement whose final lifted string hosts a certificate. Cost: zero at Layer L (the
emitted object is still a string scored by the same f), bounded construction search.
Coverage gain: rescues minimum-dark cells whose minimum arrangement hosts nothing but
a tied arrangement does. Risk: R-G3 (the arrangement census).

### 2.2 When to embed and when to extend

- **EXTEND (E1)** when the cell's NO side holds at the minimum arrangement and the
  darkness is a representation limit: the separation exists in the diff-set family and
  only the certificate form cannot express it. That is exactly the (0,0) class, and E1
  carried it alone in the banked run.
- **EMBED (E2)** only when the minimum arrangement is genuinely dark but a tied or
  longer arrangement hosts, i.e. when the darkness is arrangement-dependent. Do not
  embed when the NO side is false at every arrangement: there the darkness agrees with
  the truth and there is nothing to emit. The banked run's co-design walked all
  fitting arrangements of the two lean classes and nothing hosted: the lean shapes'
  robustness is arrangement-class-wide inside the grammar. That negative half is a
  measured datum, not a failure of the clause.
- **NEVER** the append-branch co-design (it breaches the L5 inheritance guarantee for
  cells whose honest state is agreement with a false NO side), and never the pad-value
  lever (priced at <= 1 bit on one class, rejected for determinism simplicity).

**Recommendation**: EXTEND first (E1). It is the direct generalization of the banked
one-hot currency, shares the lemma shape and the per-point label currency, and is
exact at toy scale. Keep E2 as the merge-branch fallback with its negative half
banked. If R-G1 fires (a target carrier admits no 9-packing while min-hit >= 9), the
residue moves to the fractional dual witness (section 1(c) of the banked design,
VC-W2's class), which is the pre-registered next object, not a v3 form.

---

## 3. THE ATTEMPT 3 PLAN

### 3.1 The exact 340-coverage question

Of the 680 in-window census cells, exactly 340 have their NO side true at the
C3b-minimum arrangement (min-hit >= 9):

```
80 append (min-hit 9, Attempt 1)
+ 260 merged: {(0,0): 85, (0,1): 85, (1,0): 85, (1,1): 5}   (Attempt 2)
= 340
```

The question: **does every one of those 340 emit a v3 certificate (one-hot or packing)
with S1-S4 clean?** The other 340 in-window cells have a size-8 certifier and must stay
dark: a cell emitting there would be a Trap A, since P would be asserting a NO side
that is false. The remaining 668 census pairs are out of window and are recorded with
their lengths.

### 3.2 The instance family

The complete census: every (phi, w) pair with phi of width 8 and width 10 (complete
2^8 and 2^10 string enumerations, classified by the banked instrument) and w ranging
over T's satisfying assignments. That is 1348 pairs (244 at width 8, 1104 at width 10).
The corpus's own banked certified points (A12_ON's 18 and Campaign B's 9-point F-free
support) are inside it, 27/27. No cherry-picking: this is the denominator of every
check. The in-window subset is 680 cells.

### 3.3 The counting method (measure-first)

The counts are computed by the instrument at run time, and the theorem floors are set
FROM the measured values. A floor the measure refutes is a banked negative, never an
adjusted number.

The run measures, per cell and per carrier:

- **The census anchors**: 244 + 1104 = 1348 pairs, the A-set overlap 27/27, encoder
  canonical-form failures 0.
- **The C3b application**: append 400 / merge 280 / oow 668 / no-form 0.
- **The target set**: re-derived from the measured min-hit column at the C3b-minimum
  arrangement. The frozen 340 is the banked derivation; a run-time disagreement is
  banked as a negative, and the decider is read against the re-derived set with both
  numbers stated.
- **Per cell**: |I| (the contrastive count), the F-free subset, min-hit (the budget
  instrument: the complete k <= 8 search plus brute cube enumeration over ALL
  z-containing fixed sets, 39,203 at n = 16, 22,819 at n = 15, 12,911 at n = 14), and
  the NO-side truth value.
- **Per packing emission**: k, the stage that fired, the pairwise-disjointness receipt,
  the search node counts, and the P verdict.

The theorem floors in force are the mass threshold 9 (L2 and L2-pack) and the target
340. Both are floors ON measured values: the mass lemma says every certifier has at
least k literals for the measured k, and the target is the set of cells whose measured
min-hit is at least 9. If the measurement returns min-hit 8 on a cell claimed as a
target, the floor is refuted, the cell leaves the target set, and the event is banked
as a negative with the cell named.

### 3.4 Success and kill criteria

The pre-registered decider (frozen verbatim in the v3 registration):

- **(a) SUCCESS**: 340/340 target cells emit under the v3 forms with S1-S4 clean. The
  toy coverage is complete: every target cell's killing emitted kernel-checkably,
  w-diversely, in-window, with the killing transferred.
- **(b) A PRECISE PARTIAL**: the un-emitted target cells counted per class, with the
  firing step named (packing branch per R-G1, co-design per R-G3, lift per R-L),
  classified against the traps with the reasons stated.
- **(c) Trap A / Trap B / Trap C** per the letters.

The kill conditions, stated before the run:

| name | condition | classification |
|---|---|---|
| R-G1 | no 9-packing under both stages while min-hit >= 9 | packing-gap datum, NOT a trap; residue to the fractional dual |
| R-G2 | P = 1 on an emitted cell while the exhaustive instrument finds a certifier <= 8 | Trap A; L2-pack falsified, the form dies, not the run |
| R-G3 | a target cell dark at every fitting arrangement (encoding <= 16) | arrangement-census datum, NOT a trap |
| R-G4 | any banked append carrier or receipt touched | implementation defect; the run voids; L5 verified FIRST |
| R-G5 | an emission not reproducible by a re-run | S1 failure; the run voids |
| R-E1 | no re-selection ever hosts for the robust classes | the negative half banked: arrangement-class-wide robustness |
| R-L | a lifted cell's |I| drops below 9 | falls through to packing/co-design; the lift step named |
| S3-K2 | length 15 has one emitted carrier | Trap B at the named step under the bound keying, with the mechanism's non-firing stated |
| budget | a stage-2 search exhausts 10^7 nodes on a target cell | the exactness claim is scoped to completed searches; inconclusive for that cell |

### 3.5 What each outcome banks

| outcome | banks |
|---|---|
| (a) 340/340, S1-S4 clean | the toy coverage of the NO side complete at the corpus's domain; the richer gamma's certificate visibility confirmed; the witness-balanced family; the K2 letter verdict separately |
| (b) precise partial | the per-class un-emitted counts, the firing step, the named residue and its class (packing, arrangement, lift), and the next registration's object |
| (c) Trap A | the offending cell and certifier (kill-data), the form's soundness failure, L2-pack re-derived before any re-run |
| (c) Trap B | the named step, the keying, and the mechanism's non-firing alongside |
| (c) Trap C | the bridge step that failed; the spec's exposure named |
| R-G1 | the packing-gap datum, nu < 9 <= tau, the König boundary at toy scale; the fractional dual becomes the next frozen form |
| R-E1 | the negative half: lean robustness is arrangement-class-wide in the grammar |

Every outcome is a landing: the trap taxonomy makes even a firing a datum, and the
restart rule applies to any new construction (a new registration, banked before its
run).

---

## 4. THE RISKS AND WHAT WOULD MAKE ATTEMPT 3 INCONCLUSIVE

### 4.1 The design risks (pre-registered)

The seven refuters above (R-G1, R-G2, R-G3, R-G4, R-G5, R-E1, R-L) plus the budget
scope and the K2 keying. The two structural risks are:

- **R-G1**: the packing number can be strictly below tau (the König boundary). If it
  fires on a target class, the coverage verdict is a precise partial and the residue is
  the fractional dual. This is the honest incompleteness of the integral form.
- **The K2 singleton**: if both keyings are bound and the lift stops at 15, the
  verdict is Trap B by construction even when coverage is 340/340.

### 4.2 What makes the run inconclusive

- **A registration revised after a census is seen.** The freeze is the whole contract;
  a revision restarts the run with a new registration.
- **A budget-exhausted search on a target cell.** The exactness claim is scoped to
  completed searches; an exhausted search leaves that cell unresolved.
- **An unresolved P / NO-side mismatch.** If P and the exhaustive instrument disagree
  in either direction and the cause is not isolated, neither the coverage nor the
  soundness verdict is readable.
- **A target set that differs from the frozen 340 with no banked negative.** The
  measure-first discipline requires the disagreement to be banked as a negative before
  the decider is read.
- **A new emitted carrier without its S2 receipt.** The receipts are per distinct
  carrier and inherited across cells of that carrier; a carrier with no receipt is
  unresolved.
- **A comparison-key or indexing bug.** The banked v3's first pass crashed at a
  re-check key name after completing its measurement; the log is kept, the instrument
  is fixed, the registration is not revised. A bug is not a measurement, but an
  undisclosed one voids the run.
- **Conflating the coverage verdict with the letter verdict.** 340/340 and the K2
  firing are both true in the banked run; reporting either alone is incomplete.

### 4.3 The named limits (not risks, declared)

The toy's per-point label checks are poly only because the toy's formula layer is
2-variable; at real scale the same check is coNP-flavored. The emitted NO instances
witness the constant 8, downstream of the banked floors (minDNF(16) >= 25). The
packing searches and the co-design walk are exact-bounded at toy scale, and their
scale generalization is open. These are the toy-to-real gap, carried, not hidden.

---

## 5. THE EXACT NEXT COMMANDS

From `C:\Users\Admin\Desktop\decode` (PowerShell). These are Python ground-truth runs,
NOT Lean builds. The design pass never runs them.

To reproduce the design receipt (string/tree arithmetic only, no yield columns):

```powershell
python scripts/wf_v3_design.py
```

This writes `scripts/wf_v3_design_out.json` and its log. Expected: the census anchors,
the C3b application, the lift's 5-cell touch, the 9 merge classes' arrangement census,
and the 340 derivation from banked receipts.

To execute Attempt 3 under the frozen v3 registration (Phase 0 freezes
`wf_registration_v3.json` first, then runs; about 1278 s):

```powershell
python scripts/wf_v3_attempt.py
```

This writes `wf_registration_v3.json`, `wf_attempt3_out.json`, and
`wf_attempt3_py.log`.

To read the verdict and the target column:

```powershell
Select-String -Path wf_attempt3_py.log -Pattern 'OUTCOME|EMITTED|TARGET|K2|K1'
```

```powershell
python -c "import json; d=json.load(open('wf_attempt3_out.json')); print(d.get('verdict'))"
```

For the K2-fixed successor: **no v4 instrument exists yet.** The design names the single
change (`LIFT_TO = 16` in a copy of `wf_v3_attempt.py`, with a re-frozen
`wf_registration_v4.json`). The command would be `python scripts/wf_v4_attempt.py`
only after that registration is frozen. Freezing it is a design decision for the main
session, and the registration must be banked before its run.

---

## 6. SOURCES

- `PvNP-Lean/banks/watson_witness_forward.md` (Run 865, the first attempt).
- `PvNP-Lean/banks/watson_attempt2.md` (Run 872d, Attempt 2 and the two residues).
- `PvNP-Lean/banks/watson_wf_v2_design.md` (the v2 contract and the C3b rule).
- `PvNP-Lean/banks/watson_n4_planted.md` (Run 872e, N4: planted >= random, engineering
  free).
- `PvNP-Lean/banks/watson_v3_attempt3.md` (the banked v3 design pass and Attempt 3,
  340/340 and the K2 firing).
- `PvNP-Lean/record/TETHER_VPVNP_TRANSFER_RECORD.md` :23054, :23060, :23088, :23094
  (searched, not read whole).
- `scripts/wf_v3_design.py`, `scripts/wf_v3_attempt.py`, `wf_registration_v3.json`,
  `wf_attempt3_out.json` (the banked instruments and artifacts).

NO P=NP OR P!=NP CLAIM ANYWHERE. The filters remain filters. P VS NP: OPEN. Circle.
