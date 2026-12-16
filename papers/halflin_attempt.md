# THE INPUT-DEPENDENT HALF-LEVIN REDUCTION FROM SAT: THE ATTEMPT AND THE TRAP CENSUS

```
DECIDES:      whether a poly-time procedure (phi, w), w satisfying, can emit (z, x)
              for a certification instance whose NO-side is witnessed by w ALONE,
              with z chosen input-dependently.
HOURS:        one document-only pass. No builds, no compute. String-level
              reconstruction from the banked record and the landed Lean receipts.
PRIOR CASE:   Run 861 (the half-Levin unbundling); Run 872d (Attempt 2);
              Run 875b (the forall paid once at the lemma layer); Run 881 (the
              supply-problem class: NP-type-absorbed); Run 873b / record :23060,
              :23094 (Attempt 3, 340/340 and the K2 firing).
ANALOGUE:     the membrane round trip (Fig 4): the lossy transform between scales,
              and the gap as the measurement of what the coarse description cannot hold.
LIMIT:        NO P=NP OR P!=NP CLAIM ANYWHERE, and no lower bound against any
              circuit class is attempted or banked. This is a reduction attempt;
              its failed-route census is the deliverable. Toy and structural
              grades only. The record is cited, not touched.
```

Scope line: this is an attempt-and-classify pass, not a build. It reconstructs the
setting, tries three routes on paper, and classifies each against the pre-registered
refuter. A classification is a datum, not a theorem.

---

## SETTING

### The certification instance

For a decision function `f : {0,1}^* -> {0,1}` (the decision function of an NP language
at length `n`; in the corridor's toy, `f` is the semantic property of a 2-variable
formula's truth table, evaluated exactly) and an accepted anchor `z` with `f(z) = 1`,
the **certification instance** is keyed by `z`:

- **the domain** `D_z = {z} ∪ { y : f(y) ≠ f(z) } = {z} ∪ { y : f(y) = 0 }`.
- **the task**: on input `y`, accept iff `y = z`; reject iff `f(y) ≠ f(z)`.
- **the pair witness** `x`: a point with `f(x) ≠ f(z)` (a reject), checked, not assumed
  (`P4` in the banked packing form, `PvNP-Lean/papers/witness_forward_v3_design.md` §1.2).

The task's domain is **coNP-shaped** (`REMAINING_TARGET_WORK.md` §4): "reject iff
`f(y) ≠ f(z)`" is, at real scale, a statement about all points.

### The NO side, and what a NO-side witness must be

A **certifier** is a small cube/circuit `C` with `C(z) = 1`. It is **correct** iff it
outputs `1` at `z` and `0` at every reject. The NO side of the instance is

> no certifier of size `≤ s(n)` is correct on `D_z`,

a `∀` over circuits. The NO-side **witness** the corridor banks is a **packing**
`gamma = [y_1, ..., y_k]`, `k = s+1`, of rejects whose difference sets
`diff(y_j) = {positions where y_j differs from z}` are pairwise disjoint. The mass lemma
(L2-pack, proved on paper in the design pass §1.2) forces every certifier admitting `z`
to have at least `k` literals, so no certifier of size `≤ s = k-1` exists. This
discharges the `∀` **without re-expanding it**, at one price: each `y_j` must be
labelled `f(y_j) = 0`.

The formal shape is landed. `LeanReceipts/ApexPacking.lean`:
`PackingCert (s : Nat)` (§:209-216) is
`∃ (n) (pts) (wts) (off) (b),` all points length-`n`, all `pts` ON (`satOfBits = true`),
all `off` OFF (`satOfBits = false`), `pts.length + off.length ≤ 2(s+1)`, the per-term
load bound, and the strict mass bound `s * b < wtSumG pts wts`.
`ApexPacking.kills` (:181-200) is the killing form: a packing meeting those bounds
kills every `s`-term DNF on it. `Rung12Assembly.no_correct_12_dnf` (:355) is the
`n = 10, s = 12` instance.

### The two roles of w, and the per-point label currency

`w` is a satisfying assignment of `phi`. It is **one ON point**. In the packed
certificate, the ON points are weighted and the mass `s·b < wtSum` must be exceeded,
and the OFF set must be supplied besides.

The per-point labels `satOfBits p = true` and `satOfBits o = false` are **hypotheses**
of the landed theorems (`hon`, `hoffsat` in `no_correctG`, `ApexPacking.lean` :152-153).
At toy scale the kernel closes them by evaluation: `on12_sat` and `off12_unsat` are
`rfl` (`Rung12Assembly.lean` :342-352). At real scale `satOfBits o = false` is
UNSAT - a `∀` over assignments - and `o ∉ A_s` is a `∀` over circuits. That asymmetry,
stated in the design pass §4.3 ("the toy's per-point label checks are poly only because
the toy's formula layer is 2-variable; at real scale the same check is coNP-flavored"),
is where the census below turns.

### What the reduction is asked to output

Given `(phi, w)` with `w ⊨ phi`, output `(z, x)`: an anchor `z` (`f(z) = 1`), a pair
witness `x` (`f(x) = 0`), and the NO-side witness such that `w` is it. The corridor
names the requested object a **witness-forward reduction** (record Run 861 §(2): the
half-Levin skeleton with the polarity inverted, YES-witness forwarded to NO-side), and
records that no named concept in the surveyed literature covers it.

---

## THE PRE-REGISTERED REFUTER

Unchanged, per `REMAINING_TARGET_WORK.md` item 1 and the corridor registration:

- **SUCCESS** = a poly-time procedure `(phi, w)` (with `w` satisfying) emitting `(z, x)`
  such that
  - **(i)** the certification instance is well-formed (`z` accepted, `x` a genuine pair
    witness);
  - **(ii)** `w` **ALONE** verifies the NO side - no `∀` over circuits re-expanded;
  - **(iii)** `z` is chosen **INPUT-DEPENDENTLY**, not obliviously.
- **STRUCTURAL FAILURE** = the attempt falling into
  - **TRAP A**: the witness needs the `∀` over circuits back - the coNP-shape returns;
  - **TRAP B**: `z` degenerates to an oblivious choice - back to `P/poly`.
- Every failed attempt is classified A or B, with the firing step named. The census of
  traps IS the data stream. An all-trap census is a banked negative - the obstruction
  theorem "half-Levin cannot carry the lift", formalizable.

Pre-registered third trap in the corridor (run 861 registration, not in the two-letter
form above): **TRAP C** - the naive certification-task form, where the witness
`(x, f(x))` refutes one certifier rather than the `∀`-claim; the likeliest bait.

---

## ROUTES ATTEMPTED

Each route is a candidate poly-time map from `(phi, w)` to the emitted object. Each is
carried to the exact step that decides it.

### Route 1 - direct extraction of the NO-side witness from w's bits

**Candidate.** `z := enc(phi)` (accepted, since `w ⊨ phi` witnesses satisfiability at
toy; at real scale `z` is arranged into the accept set `A_s`). The NO-side witness is
assembled from `w`: the ON set `pts` from `w` and its bit-flips, the OFF set `off` from
formulas built out of `w`'s literals. The candidate `x` is an OFF point.

**The attempt, concretely.**
- *ON supply.* `w` gives exactly one ON point, weight 1. The mass bound is strict:
  `s·b < wtSumG pts wts` needs total ON weight above `s·b ≥ s·1 = s`. One point of
  weight 1 cannot carry it for any `s ≥ 1`. Additional ON points must be other
  satisfying assignments - `w` supplies none; finding them is search, and proving a
  point OFF is worse.
- *OFF supply.* Every OFF point needs `f(o) = 0`. From one satisfying `w` there is no
  local operation yielding a guaranteed-UNSAT formula: `phi ∧ ¬(clause w satisfies)` is
  satisfiable by some other assignment; fixing all variables to `w` gives a SAT
  residual, not an UNSAT one. The only poly-time-constructible UNSAT strings are
  syntactic contradictions (`v ∧ ¬v`, or a clause and its negation) - which do not
  read `w` at all, hence are oblivious (see Route 2).
- *The label step.* To keep the OFF points non-trivial (w-dependent) one must prove
  `satOfBits o = false`, i.e. UNSAT, i.e. `∀ assignments ¬sat`. That is the `∀`
  returning. At toy scale `rfl`/`decide` hides it (2 variables); at real scale it is
  the coNP statement the design pass §4.3 names.

**Classification: TRAP A**, firing at **the OFF-point label step** (`hoffsat`:
`satOfBits o = false` for a `w`-derived `o`). The first failure is the mass supply (one
ON point), but the decisive one is the label: the only route past the supply shortfall
re-expands the `∀`. The toy's `rfl` is not a certificate of the real-scale step.

### Route 2 - derive z from phi's structure, ignoring w

**Candidate.** `z := C3b(phi)` (the canonical minimum arrangement of `phi`), `x` and the
packing from `z`'s own rejects, with `w` unused.

**The attempt.** This is poly-time and `z` is well-formed. But the emitted object is a
function of `phi` alone: the satisfying assignment `w` never enters. The half-Levin
step's entire content is that `w` **steers** (`REMAINING_TARGET_WORK.md` §5.1: "w
steers, certifies nothing"; record Run 881(d)). A construction that ignores its second
input is oblivious to it - the advice-like choice the corridor's §1 says substitutes for
the missing `∀` and lives in `P/poly`.

**Classification: TRAP B**, firing at **the steering step**: `z = z(phi)` is
`w`-invariant, so the choice of `z` is oblivious to the satisfying assignment. (If one
insists `phi` is part of the input so `z` is "input-dependent", the honest reading is
the strict one: the object that must depend on the YES witness does not, and the
reduction's second argument is dead weight.)

### Route 3 - w steers z; the packing is searched from z's own rejects (the banked hybrid)

**Candidate.** `z := C3b(phi, w)` (the input-dependent carrier), `x := gamma[0]` (a
D-reject, `f(x) ≠ f(z)` checked), the packing `gamma` found by E's exact stage-1
subset-DP / stage-2 DFS over `z`'s rejects (design pass §1.3).

**The attempt.** This is the route the corridor ran. Steering is input-dependent and
measured: `L3 0/118`, `L4 465142/465142`, 170 `w`-diverse emissions (record Run 881(b),
Run 872d). The certificate half is closed at toy: `S1`/`S2` exhaustive both directions
(39,203 cubes at `n = 16`), and the `∀` is paid once at the lemma layer (Run 875b:
"the forall is PAID ONCE at the lemma layer ... the per-instance object is the PACKED
COVER"). So `(iii)` passes at toy and `(ii)` is met **only by a w-free certificate** -
`w` steers the carrier but certifies nothing.

**The firing step.** `S3` (carrier diversity) fails. Attempt 2 (Run 872d, record
:23060): the window arithmetic prices a `0`-witness-bit constraint at 5 bits and a
`1`-bit at 3, so any both-bits `w`-injecting leaf-remake inside `n ≤ 16` admits only
`w = (1,1)`; the family carries one witness value. Attempt 3 (record :23094, design
pass §0.2): the bound `nstar` keying `K2` sees exactly one emitted carrier at length
15 - the stability singleton relocated, not dissolved. The mechanism (O2P
obliviousness) is recorded as **not** firing; the letter fires.

**Classification: TRAP B**, firing at **the `K2` stability-singleton step** (one
emitted carrier per length under the bound keying). The banked secondary boundary is
Trap A at real scale: the per-point labels this route checks by `rfl` at toy are
coNP-flavored at full size (design pass §4.3), so the same route's real-scale
instantiation would land in A at the label step.

---

## THE TETHER

Read from `watson/FIGURES_TEXT.md` (Fig 8 :39, Fig 9 :19, :44, :60, Fig 10 :42). The
figures decide the shape; the world only corroborates.

- **Fig 9 :19** - "the witness is always imported". The YES witness `w` arrives as an
  import; the framework never mints a witness. A NO-side witness is not a witness the
  search produced - it is one brought from a closure that differs (Fig 6 :23).
- **Fig 9 :44** - "Only a sealed room can be searched to the end, and no frame is a
  sealed room. So searching and finding nothing proves nothing." The NO side is an
  absence over all circuits; searching `z`'s rejects and finding a packing is evidence,
  and finding none is never a proof of absence (Fig 8 :39). The certificate must be a
  witness, not an exhausted search.
- **Fig 9 :60** - "Use filters for the budget and witnesses for the verdict. Never let
  a filter hand you a verdict." `w` is legitimately a **filter** (it steers `z`, Route
  3's measured pass). Promoting it to the **verdict** - the NO-side witness - is the
  move the census forbids: a filter that hands a verdict.
- **Fig 10 :42** - "A verifier that can reconstruct the claim cannot verify it." The
  NO-side verifier must be unable to produce the packing itself; a procedure that
  extracts the packing from `w` is a constructor wearing a verifier's clothes.

The Tether's reading: `w` is a filter and an import, never a verdict and never a
minted witness. The experiment asks the filter to become the verdict. The figures price
that as a category move, not a step - which is what Trap C already names.

---

## THE CENSUS

| route | candidate | classification | exact landing step |
|---|---|---|---|
| 1 | NO-side witness extracted from `w`'s bits | **TRAP A** | the OFF-point label `satOfBits o = false` (UNSAT, a `∀`); toy hides it at `rfl` |
| 2 | `z = z(phi)`, `w` ignored | **TRAP B** | the steering step: `z` is `w`-invariant, oblivious to the assignment |
| 3 | `w` steers `z`; packing from `z`'s rejects (banked hybrid) | **TRAP B** | the `K2` stability singleton: one emitted carrier per length; secondary Trap A at real-scale labels |

**Routes attempted: 3. Trap A: 1. Trap B: 2. Success: 0.**

The banked record's own census agrees: Trap B fired at Attempt 2 and Attempt 3 (the
`K2` step), Trap A banked empty at toy on the T1-T5 inventory but with the real-scale
label boundary named (Run 881(a), design pass §4.3), Trap C pre-registered and never
fired (record, Attempt-3 wrap: "the trap census ALL-SUPPLY-SIDE ... Trap A and Trap C
NEVER FIRED"). The banked positives ride alongside without changing the census: the
certificate half CLOSED (theorem-backed `no_correct_12_dnf`, measure-backed `S2`), and
the steering half MEASURED PASS.

**Does every route land in a trap?** On the routes attempted here, yes. The one-line
reason - this pass's own reading, not a banked theorem - is that `w` is a single
satisfying assignment, so `w` alone can verify only YES-side facts of `phi` (that `phi`
is satisfiable); the NO side is a `∀`, and a single witness discharges a `∀` only
through a lemma that re-expands it (Trap A) or by not being `w` at all (Trap B). The
strict mass bound makes the shortfall concrete: one ON point of weight 1 cannot exceed
`s·b`, and `w` supplies no OFF point.

This census is a **banked negative**: consistent with the ledger's obstruction theorem
"half-Levin cannot carry the lift" - formalizable, not formalized. It is not a proof;
it is three routes and their firing steps, which is what the refuter counts.

---

## VERDICT

**All traps.** No route met the refuter's SUCCESS. Route 1 lands in Trap A at the
OFF-point label; Routes 2 and 3 land in Trap B (steering, and the `K2` stability
singleton). The census is 3 routes / 3 traps / 0 successes, agreeing with the banked
record's all-supply-side census.

The refuter's clause `(ii)` - `w` alone verifies the NO side - is the clause no route
meets without re-expanding the `∀`. Clause `(iii)` is met at toy by Route 3 (steering),
and clause `(i)` is met by Route 3's well-formed instance, so the obstruction is
localized to `(ii)`, exactly where the record already places it (record Run 875b, Run
881(d), Run 861(1): Role-Red and Role-Blue must be the same `w`, and the quantifier flip
re-opens at the merge).

The next registration the census names, if one is taken: a `w`-injecting remake that is
diverse in-window (Attempt 2's residue), or mechanism (b)'s instance-local escape
(design pass / record Run 861(3): the avoidance route does not gate). Neither is run
here.

NO P=NP OR P!=NP CLAIM. No lower bound against any circuit class is attempted or
banked. The filters remain filters. P VS NP: OPEN. Circle.
