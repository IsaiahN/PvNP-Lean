# Banked generalization: the n-way lockstep (orders 2^k)

Status: banked as the **general form of the banked measurements**. It is a
characterization lemma over the measured objects (dial_67/69), not a new
algorithm and not a theorem about P vs NP.

## The general statement

For flat-spectrum bottom layers (Hadamard/ORTH: `W₁W₁ᵀ = nI`, row weight
`n/2`, all off-class moments exactly 0):

### Typology at every even order 2^j (poly)

At every even order `2^j` (j = 1, 2, 3, ...), the correlation is a function
of the **partition type** of the subset (which of the `2^j` indices are
equal), plus the parity class for the whole subset:

* The correlation vanishes off the whole-subset parity class
  (`a₁⊕...⊕a_{2^j} = 0` — the generalization of dial_67's 4-way off-class 0
  and dial_69's exact formula `E = n²(δ_ab+δ_ac+δ_ad) − 2n`).
* On the class it takes **values by partition type** (generalizing
  `(4): 11/256, (2,2): 3/256, (1,1,1,1): -1/256` at k=3).

Enumerating partition types is structural/poly in `n`. This level is priced.

### Fine structure at every even order 2^j (exponential)

Within each partition class, the correlation splits by **xor pattern of
the subsets** (4-subset patterns at order 8: `(2,2,2,2)` → 5/131072 vs
21/131072; distinct → -5/16777216 vs 11/16777216 — dial_69). Generalizing:

At every even order `2^j`, the fine-structure storage is `choose(m, 2^{j-2})`-ish
patterns — **exponential in the order index j**. This is the bitmap: poly
storage of values is impossible at every order above the type level.

### Lockstep (remainder re-enters)

The discarded fine structure at order `2^j` becomes the next level's input
data. There is no order at which the fine structure is exhausted at poly
cost; each order re-introduces it in refined form. The two-step repeats per
order:

1. Type priced poly (partition typology).
2. Fine structure exponential (xor/bitmap of the subsets).

## One-line version

At every n-way, the bond's type carries poly information and its fine
structure is exponential; the discarded fine structure re-enters as the
next level's input. `T` (the reading-transform) must make the remainder
shrink at every order, not just one.
