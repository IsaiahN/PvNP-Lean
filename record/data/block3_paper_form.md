# B3 — THE SELECTION-CORRECTNESS: the paper-form (run 356)
## the counting-selection lemma's Lean shape + the toy's instantiation

**Provenance:** the Lupanov-selection session (`lupanov_selection_session.md`,
the counting-selection lemma's two consumption sites), the B0 substrate
(kernel-checked), the body draft's B3. **No P vs NP claim.**

---

## 1. THE ABSTRACT LEMMA (the Lean form, the core)

**The counting-selection lemma:**
```lean
theorem counting_selection {α : Type} (l : List α) (V : α → Bool)
    (hbound : (l.filter (fun x => !V x)).length < l.length) :
    ∃ x ∈ l, V x = true
```
— the existence half (the filter's cardinality arithmetic: strictly fewer
invalid than total ⟹ some valid). **The find half** (the fixed enumeration):
```lean
theorem counting_selection_find ... : ∃ i, i < l.length ∧ V l[i] = true
```
— the index ≤ the count bound (the selection's determinism: the enumeration
finds one without searching the structure).

**The kernel-cost:** trivial (the List.filter's length arithmetic + the
membership) — the lemma is the B-blocks' easiest.

## 2. THE TOY'S INSTANTIATION (the consumption site)

- **ℱ = the candidate family:** the toy's ON points of {0,1}^n not in A_s
  (the rule's selection pool);
- **V = the validity predicate:** the conjunction the body's step consumes —
  (i) the label ON (satOfBits p = true), (ii) the separation/extension
  validity (the C1 half: p ∉ A_s's points — trivial for the pool), (iii)
  the B1b exchange-set's existence (the SLACK half — O1′'s territory: the
  promotion-set exists for p's collisions);
- **The count bound's source:** the sparsity datum (|A_s| ≪ 2^n) for the
  label/separation halves; the O1′ counting argument for the slack half —
  the two halves' bounds COMPOSE (the intersection of the valid sets is
  nonempty when each exclusion's count is bounded and the total is strict).

## 3. THE HONEST DECOMPOSITION (what B3 does and doesn't carry)

- **B3 carries:** the abstract lemma + the composition of the two halves'
  bounds (the intersection's nonemptiness via the union-bound arithmetic);
- **B3 does NOT carry:** the O1′ exchange-set's existence itself (that is
  the bridge's/B1b's remaining piece — B3 CONSUMES it as the bound's input);
- **The relation to the census:** the dual-diff census (run 341) is the
  rule's actual selections' record — the empirical shadow of the count
  bound (every step's selection valid, 0 misses).

## 4. THE FALSIFIER

A candidate family where the two halves' bounds compose to ≥ |ℱ| (the
intersection empty despite each half's bound) — the union-bound
arithmetic's failure mode; the census's 0-misses is the empirical shadow.

## 5. THE LEAN ROUTE

Block3: the abstract lemma (~1 session, trivial) + the composition lemma
(the bounds' intersection, ~1 session) + the toy's instantiation (the
satOfBits/point-pool wiring, ~1 session). The B-blocks' lightest.

*Circle unchanged. No P vs NP claim.*
