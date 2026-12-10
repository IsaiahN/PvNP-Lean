# THE CURRENCY-AGNOSTICISM CHECK — is the kernels lemma layer already
# currency-agnostic, and is the pipeline built for currencies?

Written 2026-12-08. Subagent pass, DOCUMENT-ONLY from the LANDED SOURCE
(fires on the Q58S landing, Run 898; the vantage follow-up #5). NO builds, NO
compute. This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main
session stamps). NO P=NP OR P!=NP CLAIM anywhere — the check is about the
LANDED SOURCE's structure; the filters remain filters.

Read VERBATIM: `LeanReceipts\LeanReceipts\CoveringLemma.lean` (the landed
lemma layer), `LeanReceipts\LeanReceipts\Q54PipelineBase.lean` (the landed
generic instance layer), `scripts\q54_pipeline.py` (the emitter),
`watson_q58_currency.md` (Run 898), `watson_q54_pipeline.md` (Run 890).

---

## The header

```
DECIDES:     whether the covering lemma's structures are ABSTRACT FINITE SETS
             at the lemma layer (vs position-keyed), and whether the Q54
             pipeline is built for re-instances — i.e. whether Run 898's
             re-location branch is INSTANCE-SUBSTITUTION the pipeline absorbs
             mechanically.  ANSWERED, three-part, from the verbatim source:
             (1) THE KERNELS LEMMA LAYER IS ALREADY CURRENCY-AGNOSTIC — the
             abstract layer (§1/§2 + `acc_bounded`) quantifies over
             `variable {α : Type} [DecidableEq α] {β : Type} {k m : Nat}`; the
             difference structures are `diff : Fin k → Finset α` — ABSTRACT
             FINITE SETS, the points are an abstract type β, the budget is
             `wit.card`; NO definition or theorem in the abstract layer
             mentions input positions, bit indices, n-bit strings, or the
             carrier's representation (every §1-§2 signature quoted verbatim
             below).  TWO NAMED PINS exist elsewhere in the file:
             `onehot_specialization` pins `Fin 16` GRATUITOUSLY (the named-
             not-staged lift: `Fin k → α`, one word); `s01_bounded` pins
             `Fin n` INTRINSICALLY (the Σ⁰₁ bounded-existential needs a
             bounded universe — the S1₂ signature it exists to state).  The
             §3 toy instance (Fin 16, satOfBits) is position-keyed BY DESIGN —
             it is the lemma layer's α := Fin 16 substitution, not a leak.
             (2) THE PIPELINE IS BUILT FOR RE-INSTANCING, NOT RE-CURRENCY:
             `Q54PipelineBase` is carrier-generic POSITION-currency
             (`variable {n : Nat}`, points `Fin n → Bool`, masks
             `Finset (Fin n)`), but its packaging theorem `no_cube_correct`
             is DATA-FREE (any carrier, any masks, any realizing points; the
             hypotheses are the generated file's decide-checks) and its ONLY
             lemma-layer consumption is the AGNOSTIC `minhit` via the generic
             `pcert_L0`.  A new certifier CLASS needs a new generic-layer
             module (one-time capital, exactly what Q54PipelineBase was:
             18.2 s).  (3) THE RE-LOCATION BRANCH IS INSTANCE-SUBSTITUTION
             PLUS ONE NAMED ~6-LINE GENERIC THEOREM: the landed
             `no_cube_correct` requires `hdisj` (pairwise disjointness) AND
             `hks : s + 1 = k` — the PACKING demand; Run 898's re-location
             cells are τ-FORM (τ_cover = 10 > ν = 9 — the disjointness is
             exactly what FAILS there), so they are NOT instances of the
             landed theorem; the disjointness-free τ-form consumption
             (`no_cube_correct_tau`, stated below, ~6 lines, named-not-staged)
             is the one new capital item, after which the pipeline absorbs
             the τ-cells mechanically.  THE RECIPE: the generated file shape
             is today's emitter output with TWO deltas (D1: the mask
             selection = ALL minimal masks, the full-minimal-mask cover;
             D2: the consumption theorems cite `no_cube_correct_tau` + the new
             emitted datum `tau_exact` — the τ_cover = s+2 exact check —
             instead of consuming disjointness); the Φ(z,M) partial-
             assignment sets need NOT be emitted (Run 898's isomorphism lemma
             — Φ-disjointness ⟺ position-disjointness, verified at 3⁸ and
             3¹⁰ exhaustive scans — licenses the mask-form instance; a
             literal PA-form instance is within the lemma layer's reach but
             buys nothing); the budget enters in its TWO-COORDINATE form
             (B_sharp = s+1 = 9 consumed; B_decl = 2s = 16 recorded; the count
             coordinate ≤ 2^B recorded, the meet is width-only).  THE COST:
             ~0.1-0.5 s Python + ~50-80 s Lean per window (the measured law's
             ~15 s fixed floor + O(k·n) decide work at k = 19/18), the
             `tau_exact` decide (~∑_{i≤9}C(17,i) ≈ 50k subsets × 19 masks)
             the ONE flagged kernel-cost item with a named emission fallback
             (per-width split — still pure data).  First application: the
             2 EXACT SHARP MEETS at n = 17 (the toy tier, the cube class);
             the corpus windows stay position-currency (Run 898 §6 —
             circuit-class facts, no query-currency wall exists there).
HOURS:       this doc pass ~1 (read 4 landed sources verbatim + the
             classification + the recipe; no builds, no compute).
PRIOR CASE:  Run 898 (the currency split, the isomorphism lemma, the
             re-location cells, the two-coordinate budget); Run 890 (the
             pipeline, the substitution verdict, the ~36-41 s/window law, the
             layer map); Run 874b (the family-agnostic covering lemma LANDED
             — this check's subject); Run 883 (the frozen curve data the
             emitter consumes); Q34 (the wit ≥ τ_cover lemma class-free).
ANALOGUE:    the three-tier compilation pattern the Q54 doc's own layer map
             states (lemma layer / generic instance layer / per-window pure
             data) — currency-agnosticism is precisely the claim that tiers
             1-2 are instance-data-free, checked here verbatim; LP duality's
             ν/τ pair — the two landed consumption theorems (the packing-form
             `no_cube_correct`, the τ-form `no_cube_correct_tau`) mirror the
             two supply objects Run 898 separated.
LIMIT:       document-only — the recipe's kernel costs are ESTIMATES from
             Run 890's measured law, not measurements; the `tau_exact` decide
             cost at n = 17 is the one unmeasured item; the compact
             certificate form for τ_cover ≥ B+1 stays Run 898's named open
             object; the certifier-class boundary is NOT currency-robust
             (Run 898 §3's exhibits — the recipe's Lean tier formalizes the
             CUBE class; the tree class is a new generic module, named-not-
             staged); toy scale (n ≤ 17) throughout; no P=NP or P!=NP claim
             anywhere — the filters remain filters.
```

---

## §1 THE CLASSIFICATION (every definition and theorem, cited verbatim)

### §1.1 `CoveringLemma.lean` — the abstract layer: CURRENCY-AGNOSTIC

The section universes, verbatim (line 117):

> `variable {α : Type} [DecidableEq α] {β : Type} {k m : Nat}`

α is the difference objects' type, β the points' type — BOTH abstract. Every
§1/§2 item quantifies over them. The classification (the signature is the
citation; all quoted verbatim from the file):

| # | Item | Verbatim signature (the load-bearing part) | Verdict |
|---|------|---------------------------------------------|---------|
| 1 | `Cert` | `structure Cert (α : Type) (β : Type) where wit : Finset α; verdict : β → Bool` | AGNOSTIC — the witness set is a finite set of ABSTRACT objects; the verdict a Bool function on points; no representation |
| 2 | `Cover` | `structure Cover (α : Type) (β : Type) (k : Nat) where z : β; rej : Fin k → β; diff : Fin k → Finset α` | AGNOSTIC — **the difference structures are `Finset α`: ABSTRACT FINITE SETS, not position sets. THE ANSWER'S CORE.** |
| 3 | `CorrectOn` | `c.verdict cv.z = true ∧ ∀ j : Fin k, c.verdict (cv.rej j) = false` | AGNOSTIC |
| 4 | `PairDisj` | `∀ i j : Fin k, i ≠ j → Disjoint (cv.diff i) (cv.diff j)` | AGNOSTIC |
| 5 | `IndepAll` | `c.verdict (cv.rej j) = false → (cv.diff j ∩ c.wit).Nonempty` | AGNOSTIC |
| 6 | `IndepF` | `(F i).verdict (cv.rej j) = false → (cv.diff j ∩ (F i).wit).Nonempty` | AGNOSTIC |
| 7 | `list_all_false` | `(L : List α) (p : α → Bool) ... ∃ x ∈ L, p x = false` | AGNOSTIC |
| 8 | `pigeon_finset_family` | `∀ (𝒟 : Finset (Finset α)) (wit : Finset α), ... 𝒟.card ≤ wit.card` | AGNOSTIC |
| 9 | `minhit` | `{k : Nat} {D : Fin k → Finset α} {wit : Finset α} ... k ≤ wit.card` | AGNOSTIC — the engine `no_cube_correct` consumes |
| 10 | `frac_covering` | `(D : Fin k → Finset α) (w : Fin k → Nat) (wit : Finset α) ... (hload : ∀ x : α, ...)` | AGNOSTIC (the load constraint over abstract α) |
| 11 | `minhit_of_frac` | `(D : Fin k → Finset α) (wit : Finset α) ... k ≤ wit.card` | AGNOSTIC |
| 12 | `no_correct_all` | `(cv : Cover α β k) ... (c : Cert α β) (hbudget : c.wit.card < k) : ¬ CorrectOn c cv` | AGNOSTIC |
| 13 | `no_correct_family` | `(F : Fin m → Cert α β) (cv : Cover α β k) ... (hbudget : ∀ i, (F i).wit.card < k) : ∀ i, ¬ CorrectOn (F i) cv` | AGNOSTIC — the per-window consumption's target |
| 14 | `no_correct_family_finset` | `(𝒞 : Finset (Cert α β)) (cv : Cover α β k) ...` | AGNOSTIC |
| 15 | `no_correct_s` | `(𝒞 : Finset (Cert α β)) (cv : Cover α β (s + 1)) ... (hbudget : ∀ c ∈ 𝒞, c.wit.card ≤ s)` | AGNOSTIC |
| 16 | `plantedCheck` | `(cv : Cover α β k) (budget : Cert α β → Bool) : Bool` — reads only `cv.diff` | AGNOSTIC (k + k² decidable checks on Finsets) |
| 17 | `plantedCheck_nonempty` / `plantedCheck_disj` | same universes | AGNOSTIC |
| 18 | `Presentation` | `inductive Presentation : Type where \| enumerated \| predicative \| arbitrary` | AGNOSTIC (no data) |
| 19 | `classification_main` | `(cv : Cover α β k) (hindep : IndepAll cv) ...` — all four consumption forms over `Cert α β` | AGNOSTIC ("The family parameter's size m enters NOWHERE in the verification" — the file's own words, verified) |
| 20 | `classification_covers_presentations` | same universes, match on `Presentation` | AGNOSTIC |
| 21 | `verdict_locality` | `{k : Nat} {β : Type} [DecidableEq β] (cv : Cover α β k) (c c' : Cert α β) ...` | AGNOSTIC (per-point, β abstract) |
| 22 | `acc_bounded` (§5) | `(cv : Cover α β k) (hdisj : PairDisj cv) (c : Cert α β) ...` | AGNOSTIC |
| 23 | `mass_ineq_specialization` | `(s : Nat) : s * 1 < s + 1` | AGNOSTIC (pure Nat) |
| 24 | `card_filter_card_le` | `{α} [DecidableEq α] (F : Finset (Finset α))` | AGNOSTIC |
| 25 | `termSat_map_map` | `{n : Nat} (f : Fin n → Lit) (g : Fin n → Bool)` | ARITY-GENERIC — n free, consumed generically by both tiers; the Lit/litSat object language is the toy's but no fixed width; not a leak |

THE VERBATIM CHECK (refuter R1): the file's own doc states the claim (lines
20-22) — "for ANY finite family F (`Fin m → Cert`), any cover with k
pairwise-disjoint nonempty difference structures, and the certifier-
independence of those structures ... no member of F within budget < k is
correct on the cover" — and the 25 signatures above confirm it: **no
definition or theorem in the abstract layer mentions input positions, bit
indices, n-bit strings, or the carrier's representation.** The lemma
quantifies over ANY finite family with ANY finite difference structures.

### §1.2 `CoveringLemma.lean` — the toy instance (§3): POSITION-KEYED, BY DESIGN

`toyZ : List Bool`, `toyZf : Fin 16 → Bool`, `toyD : Fin 9 → Finset (Fin 16)`,
`gammaOf`, `rej`, `diffZ (y : Fin 16 → Bool)`, `mem_diffZ`, `toyZ_label` /
`gamma_label` (satOfBits), `gamma_diff`, `toyD_nonempty`, `toyD_disjoint`,
`cubeLit` / `toyCube` / `toyCert : Cert (Fin 16) (Fin 16 → Bool)`,
`toyCert_self`, `lit_refuses`, `toyCert_L0`, `toyCover`, `toy_instance`,
`toy_minhit_tight`, `toyFam : Finset (Finset (Fin 16))`, `toyFam_card`,
`toy_enumerated_killed`, `toy_classification`, `toy_plantedCheck` —
ALL pinned to `Fin 16` / `satOfBits` / `List Bool`. **NOT leaks**: these are
the landed instance — the lemma layer's α := Fin 16 substitution (the doc
calls it "THE TOY INSTANCE (the instance)"); the pipeline re-landed the L0
half generically (`pcert_L0`), so nothing downstream is bound to them.

### §1.3 THE TWO NAMED PINS (refuter R1's honest discharge — a claim that ALL
### of `CoveringLemma.lean` is agnostic would fire R1; the correct claim is
### the ABSTRACT LAYER)

- **P1 — the gratuitous pin: `onehot_specialization`** (lines 781-784),
  verbatim: `{k : Nat} {β : Type} (pos : Fin k → Fin 16) (hinj :
  Function.Injective pos) (c : Cert (Fin 16) β) (hhit : ∀ j, pos j ∈ c.wit) :
  k ≤ c.wit.card` — β and k are generic, the position universe is pinned to
  `Fin 16`, GRATUITOUSLY: the proof (`refine minhit (D := fun j => {pos j})
  ...`) uses only `Finset α` structure. **THE MINIMAL GENERALIZATION
  (named-not-staged): `onehot_specialization_general {k : Nat} {α : Type}
  [DecidableEq α] {β : Type} (pos : Fin k → α)` — a one-word change; the
  proof body is unchanged; zero downstream impact (the pipeline's one-hot
  content is decide-checked per window; nothing consumes this theorem).**
- **P2 — the intrinsic pin: `s01_bounded`** (lines 853-856), verbatim:
  `{k n : Nat} (D : Fin k → Finset (Fin n)) (wit : Finset (Fin n)) ... (hhit :
  ∀ j, ∃ i : Fin n, i ∈ D j ∧ i ∈ wit) : k ≤ wit.card` (and
  `CoveringS12Feasibility`'s second conjunct, same `Fin n`). **NOT a leak for
  the currency question**: the Σ⁰₁-bounded form needs a BOUNDED universe for
  the existential (∃ i : Fin n) — that IS the S1₂ signature the theorem exists
  to state (the file's §5: "bounded existentials over the position
  universe"); the abstract statement (`CoveringS12Feasibility`'s FIRST
  conjunct, `∀ (α : Type) [DecidableEq α] ...`) is already landed alongside
  it. The S1₂ reading is position-currency by design, declared in the doc.

### §1.4 `Q54PipelineBase.lean` — carrier-generic POSITION-currency

ALL of it is position-currency, carrier-generic (verbatim signatures):

- `variable {n : Nat}` — the arity is free; the currency is not.
- `pdiff (z y : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i =>
  y i ≠ z i)` — positions.
- `pcubeLit / pcube / pcert (z : Fin n → Bool) (S : Finset (Fin n)) : Cert
  (Fin n) (Fin n → Bool)` — the cube certifier, carrier-parameterized.
- `pcert_verdict_eq`, `plit_refuses` — generic in n.
- `pcert_L0` — "for EVERY carrier at once" (the file's own words,
  lines 95-98): the window-invariant independence discharge.
- `no_cube_correct {n k s : Nat} (z : Fin n → Bool) (D : Fin k → Finset
  (Fin n)) (y : Fin k → Fin n → Bool) (hdiff : ∀ j, pdiff z (y j) = D j)
  (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (D i) (D j)) (hks : s + 1 = k)
  (S : Finset (Fin n)) (hS : S.card ≤ s) : ¬ CorrectOn (pcert z S)
  (⟨z, y, D⟩ : Cover (Fin n) (Fin n → Bool) k)` — **THE DATA-FREE PACKAGING
  THEOREM: any carrier, any masks, any realizing points; its proof consumes
  `minhit` (AGNOSTIC) via `pcert_L0` (generic). THE PIPELINE'S SINGLE
  PER-WINDOW CONSUMPTION POINT.**

**VERDICT: the pipeline is NOT currency-agnostic — it is the
position-currency generic instance layer — but it IS built for
re-INSTANCING**: the per-window residue is pure data (Run 890's substitution
verdict, verified against the emitter below). A new CERTIFIER CLASS (e.g.
the depth-≤B tree class) needs a new generic-layer module — one-time capital,
exactly what Q54PipelineBase itself was (measured 18.2 s, paid once).

### §1.5 `scripts/q54_pipeline.py` — the emitter: position-keyed DATA,
### currency-neutral SHAPE

The generated file's contents (emitter lines 118-220, verbatim shape):
`carrier : List Bool` (n bits — POSITION-keyed data), `zf`, `masks : Fin k →
Finset (Fin n)` (position sets), `gammas : Fin k → List Bool`, `rejOf`,
`instCover`, `carrier_label` / `gamma_labels` (satOfBits decides),
`masks_nonempty`, `masks_disjoint`, `masks_diff`, then the TWO consumption
theorems, each ONE line — verbatim from the emitter:

> `inst_no_member (S : Finset ({fin_n})) (hS : S.card ≤ {budget}) : ¬
> CorrectOn (pcert zf S) instCover := by refine no_cube_correct (s :=
> {budget}) zf masks rejOf masks_diff masks_disjoint (by omega) S hS`

> `inst_family (m : Nat) (F : Fin m → Finset ({fin_n})) (hF : ∀ i, (F
> i).card ≤ {budget}) : ∀ i, ¬ CorrectOn (pcert zf (F i)) instCover := fun i
> => inst_no_member (F i) (hF i)`

plus `inst_minhit_tight`, `inst_plantedCheck`, and the check module's
`check_all` re-conjunction (lines 230-267). **VERDICT: the DATA is
position-keyed; the SHAPE (pure data + kernel decide-checks + one
consumption-theorem application) is currency-neutral** — the shape Run 890
banked as "pure witness data + kernel decide-checks + ONE
consumption-theorem application."

---

## §2 THE COMPOSITION VERDICT

**(1) IS THE KERNELS LEMMA LAYER ALREADY CURRENCY-AGNOSTIC? YES — verbatim.**
The abstract layer's 25 items quantify over `α`/`β` abstract; the difference
structures are `Finset α` — abstract finite sets; the budget is `wit.card`;
nothing mentions positions, bit indices, or the carrier's representation.
The two named pins (P1 gratuitous, P2 intrinsic) are OUTSIDE the abstract
layer's consumption path and are named with their lifts above.

**(2) IS THE PIPELINE BUILT FOR CURRENCIES? BUILT FOR RE-INSTANCING, with one
shape-binding at the packing form.** The generated file is pure data; the
packaging theorem is data-free; the lemma consumed is agnostic. BUT the
landed `no_cube_correct` **requires `hdisj` (pairwise disjointness) AND
`hks : s + 1 = k` — the PACKING demand** (k = budget+1, supplied BY the
disjointness through `minhit`). Run 898's re-location cells are τ-FORM: the
supply object is τ_cover = 10 > ν = 9, i.e. **the disjointness is exactly
what FAILS there** (ν = 9 means no 10 pairwise-disjoint structures exist; the
full-minimal-mask cover's k = 19/18 masks are NOT pairwise disjoint). So the
τ-cells are NOT instances of the landed theorem as-is: the packing-form
pipeline at these carriers selects only ν = 9 masks (k = 9 = s+1, budget 8)
and lands one tier SHORT of the sharp demand (kills ≤ 8, not ≤ 9).

**THE ONE NAMED GENERIC THEOREM (the τ-form consumption, ~6 lines,
named-not-staged — this pass does not build it):**

```lean
theorem no_cube_correct_tau {n k s : Nat} (z : Fin n → Bool)
    (D : Fin k → Finset (Fin n)) (y : Fin k → Fin n → Bool)
    (hdiff : ∀ j, pdiff z (y j) = D j)
    (hnotrans : ∀ S : Finset (Fin n), S.card ≤ s → ∃ j, D j ∩ S = ∅)
    (S : Finset (Fin n)) (hS : S.card ≤ s) :
    ¬ CorrectOn (pcert z S) (⟨z, y, D⟩ : Cover (Fin n) (Fin n → Bool) k) := by
  intro hcorr
  obtain ⟨_, href⟩ := hcorr
  have hhit : ∀ j, (D j ∩ S).Nonempty := by
    intro j; rw [← hdiff j]; exact pcert_L0 z S (y j) (href j)
  obtain ⟨j, hj⟩ := hnotrans S hS
  rw [hj] at hhit
  exact absurd (hhit j) (by simp)
```

**NO `hdisj`, NO `hks` — the formal mirror of Run 898 §5: "the τ-route never
needs [the disjointness]".** The demand's numeric form: `hnotrans` at width
≤ s ⟺ τ_cover ≥ s+2 — budget+1, "the SAME NUMERIC FORM as the position
currency" (Run 898 §2's own finding). The independence half is UNCHANGED
(`pcert_L0`, generic, paid once — Run 890's "the independence discharge
re-keys NOT AT ALL", verified).

**THE Φ-SETS DO NOT NEED TO BE EMITTED.** Run 898's isomorphism lemma
(Φ(z,M_i) ∩ Φ(z,M_j) ≠ ∅ ⟺ M_i ∩ M_j ≠ ∅, verified at the 3⁸ and 3¹⁰
exhaustive scans) licenses the Lean instance to stay at α := Fin n with the
masks as the difference structures — the query-currency READING of the
instance is banked, not re-proven per window. A literal PA-form instance
(α := the partial-assignment type, diff j := Φ(z, M_j) : Finset PA) IS within
the lemma layer's reach (it is just another α — the layer's agnosticism is
exactly what makes it reachable) but buys nothing and costs a datatype plus
per-pair decides. THE RECIPE USES THE MASK-FORM.

**COMPOSITION VERDICT, one line: lemma-layer-agnostic (verbatim) +
pipeline-data-free ⇒ the re-location is pure instance-substitution AFTER one
named ~6-line generic addition; the packing-form cells (every banked meet)
absorb with ZERO new Lean, the τ-cells absorb once `no_cube_correct_tau`
lands.**

---

## §3 THE RE-LOCATION RECIPE (the exact generated-file shape + the cost)

First application: **the 2 EXACT SHARP MEETS at n = 17** — carriers
`11110101000000101` (19 minimal masks, τ_cover = 10 = s+2, ν = 9) and
`11111101010000100` (18 minimal masks, τ_cover = 10 = s+2, ν = 9) — Run 898
§5's table, the toy tier (the cube class, `pcert_L0`'s independence
discharge).

### §3.1 The generated file shape — delta vs the emitter's current output

**UNCHANGED (the emitter emits them verbatim as today):**
imports (`LeanReceipts.CoveringLemma` + `LeanReceipts.Q54PipelineBase`);
`carrier` / `zf`; `gammas` / `rejOf`; `instCover` (k = 19/18 = the minimal-
mask count); `carrier_label`; `gamma_labels` (k satOfBits decides); 
`masks_nonempty`; `masks_diff` (the correspondence — the L0 hop's data);
`inst_family` (one line off the pointwise theorem, form unchanged);
`inst_minhit_tight` — now the τ-witness form: emit the banked τ-witness set
S_τ (|S_τ| = 10) as `⟨S_τ, by decide, by ...⟩` : S_τ.card = 10 ∧ ∀ j, masks j
∩ S_τ ≠ ∅; `inst_plantedCheck` (k nonemptiness + k² disjointness — still true
data at these carriers, emitted but NOT the demand's source); `check_all`
re-conjoins all of it.

**DELTA D1 — the mask selection rule.** ALL minimal masks (the
full-minimal-mask cover, Run 898 §5's rule) instead of the max-disjoint-family
rule (emitter lines 76-92's exact descending search): k = 19/18 at the two
n=17 carriers. The banked profiles' `minimal_masks` are already in
`q35_curve_out.json` lane1 — the emitter change is one rule swap, the ground
truth's fresh re-derivation unchanged.

**DELTA D2 — the consumption theorems + the new datum.**

```lean
-- the NEW emitted datum (the ascending subset scan's output, decide-checked;
-- τ_cover = 10 EXACT = s+2 — the deficit-0 sharp meet):
theorem tau_exact : ∀ S : Finset (Fin 17), S.card ≤ 9 → ∃ j, masks j ∩ S = ∅ := by
  decide   -- the one flagged kernel-cost item, see §3.3

-- the consumption theorem (ONE line, the τ-form):
theorem inst_no_member (S : Finset (Fin 17)) (hS : S.card ≤ 9) :
    ¬ CorrectOn (pcert zf S) instCover := by
  refine no_cube_correct_tau (s := 9) zf masks rejOf masks_diff tau_exact S hS

theorem inst_family (m : Nat) (F : Fin m → Finset (Fin 17))
    (hF : ∀ i, (F i).card ≤ 9) :
    ∀ i, ¬ CorrectOn (pcert zf (F i)) instCover :=
  fun i => inst_no_member (F i) (hF i)
```

**The budget's TWO-COORDINATE form, as declared data in the file:** 
`B_sharp = s+1 = 9` (the width coordinate — CONSUMED by `tau_exact`'s width
bound), `B_decl = 2s = 16` (declared, RECORDED not consumed — the meet here
is at the sharp column), the count coordinate (verdict-space ≤ 2^B — Run 898
§2's refuted-linear-guess finding: exponential, never 2s+1) RECORDED as a
comment. The meet is width-only. `masks_disjoint` stays emitted as data
(`inst_plantedCheck` consumes it) but the τ-theorem does NOT — the honest
marker of the form re-location.

**What the consumption theorems BECOME:** `inst_no_member_tau` at budget 9 =
the sharp s+1 — killing one MORE tier than the packing form's 8 at these
carriers (the deficit-0 meet); `inst_family` unchanged in form — ANY finite
family `Fin m → Finset (Fin 17)` of ≤9-fixed cubes killed with ZERO per-member
work (`no_correct_family`'s per-window consumption, the agnostic lemma
layer's target).

### §3.2 The new generic capital (one-time)

`no_cube_correct_tau` added to `Q54PipelineBase.lean` (~6 lines above): one
build, ~18 s measured for the base module's class of change, paid once, never
re-keyed. Named-not-staged here.

### §3.3 THE COST

- **Python:** the ground truth already re-derives the minimal masks fresh;
  add the τ scan (Run 898's followup instrument already computes τ_cover = 10
  EXACT by the ascending subset scan — wire its output as the emitted
  `tau_exact` datum): **~0.1-0.5 s per window** (vs the measured 0.021-0.037 s
  — still sub-second; the packing-form cells stay at the measured ~0.04 s).
- **Lean:** the measured law (Run 890 §4: a ~15 s FIXED replay floor +
  O(k·n + k²) decide work; k = 7 → 10 grew the window 36 → 41 s). At k = 19,
  n = 17 the label/diff/disjoint decides scale ~2×: **estimate ~50-80 s per
  window** IF the `tau_exact` decide holds within the 10⁸-heartbeat budget —
  **the ONE flagged kernel-cost item: ~∑_{i≤9} C(17,i) ≈ 50k subsets × 19
  masks ≈ ~10⁶ membership tests in one decide.** Named emission fallback (both
  forms still pure data + kernel decides, no manual proof): split `tau_exact`
  per width (10 theorems, one per S.card ≤ 9 stratum) or per-mask-family;
  the compact certificate form for τ_cover ≥ B+1 — which would shrink this
  datum to a checkable witness — stays **Run 898's named open object** and is
  NOT presumed here.
- **THE PILOT'S COST VERDICT:** the re-location path's verification layer is
  **minutes, not manual-campaign hours** — sub-90 s per τ-window at the toy
  tier (the sub-minute claim holds verbatim for the packing-form cells and
  for the τ-cells modulo the `tau_exact` emission shape). This is the
  formal content of "the verification layer re-keying per currency in under
  a minute" (the question's framing), scoped honestly: near-instant AT THE
  PIPELINE'S OWN SCALE.

---

## §4 THE HONEST BOUNDARY

- **The recipe's FIRST application is the 2 exact sharp meets at n = 17** —
  the τ-cells' certificates as Lean instances at the TOY TIER (the cube class
  standing in via `pcert_L0`; the sharp column). The n = 16 τ-rich cell
  (`1111110100000000`: τ = 9 > ν = 8) is NOT a meet (9 < 10) — the recipe
  lands a window only when τ_cover ≥ B+1 there.
- **The corpus windows stay position-currency.** Run 898 §6: at every corpus
  killing window n ≤ B at BOTH keyings — the query-currency NO side is FALSE
  at every carrier; the corpus walls (the banked proven declared deficits
  17/45/53) are **circuit-class facts with no query-currency existence**.
  The recipe does NOT apply there — nothing to re-locate; Run 898's
  circuit-class facts stand untouched.
- **The certifier-class boundary is NOT currency-robust** (Run 898 §3's
  exhibits: the walls transversal tree costs 13 gates > 8; the exact-match
  tree 21 gates > 8 — the tree class strictly relaxes the circuit class,
  lossy both ways). The recipe's Lean tier formalizes the CUBE class, whose
  τ-form kill is licensed by `pcert_L0` (the toy's own certifier class);
  extending to the depth-≤B tree class is a NEW generic-layer module (the
  `pcert`-analogue) — one-time capital, named-not-staged.
- **The `tau_exact` decide's kernel cost is the recipe's one unmeasured
  item** (§3.3); the compact certificate form for τ_cover ≥ B+1 stays Run
  898's named open object.
- **No P=NP and no P!=NP claim of any kind.** Every object above is a FILTER
  on the landed verification structure; the filters remain filters. The
  check is about the LANDED SOURCE's structure only — no supply search was
  run, no instance constructed, no carrier's data altered. Run 890's named
  residue (the supply line) is untouched and remains upstream.
- **Refuters (pre-registered / honored):**
  - **R1 (an agnosticism claim must cite the VERBATIM definitions) —
    HONORED.** Every agnostic classification above cites the verbatim
    signature; the two pins are NAMED (a claim that ALL of
    `CoveringLemma.lean` is agnostic would fire R1 — the correct claim is
    the ABSTRACT LAYER, with `onehot_specialization`'s gratuitous `Fin 16`
    and `s01_bounded`'s intrinsic `Fin n` declared).
  - **R2 (a recipe claimed mechanical must name the generated file's exact
    shape against the emitter's output) — HONORED.** §3.1 names the exact
    deltas D1/D2 line-by-line against the emitter's verbatim output
    (emitter lines 118-220 + the check module 230-267), including what stays
    byte-identical and what the new datum is.
- TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).

Prior cases: Run 898 (the currency split, the isomorphism lemma, the
re-location cells, the two-coordinate budget); Run 890 (the pipeline, the
substitution verdict, the ~36-41 s law, the layer map); Run 874b (the
family-agnostic lemma LANDED); Run 883 (the frozen curve data); Q34 (the
wit ≥ τ_cover lemma, class-free). This file adds the agnosticism verdict
(verbatim-classified), the composition verdict (the one named generic
theorem the τ-form needs), and the re-location recipe (the exact
generated-file shape + the cost + the flagged kernel-cost item).

Run artifacts: this file; `Temp\opencode\agnostic_doc.log`. NO LEAN BUILD,
NO COMPUTE. Circle.
