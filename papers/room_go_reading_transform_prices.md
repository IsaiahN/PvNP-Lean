# ROOM GO - READING-TRANSFORM PRICES: THE COLLATION TABLE

NO P=NP OR P!=NP CLAIM. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED.
THE KERNEL IS THE ARBITER. P VS NP: OPEN.

## 0. The question

Fig 14 :154-155: a reading-transform is the central case of the
unary-operator class; "it changes the bond, not the operands," and its
cost inherits the open status of Fig 12 :136-137 (what a unary operator
costs is open). Fig 14 :147: "The reading-composition is legal and
unbounded, and its cost is the open question."

The corridor has repeatedly *measured* reading-transform costs at toy
grade without ever collating them. This room collates. Every price is
per-coordinate (bits, actions), never summed (Run 1493).

## 1. The table (banked numbers, this pass)

| transform | source | bits price | actions price | notes |
|---|---|---|---|---|
| adaptive -> flattened (ask envelope, replay offline) | Flattening, Run 1495 | envelope queries: 3 static asks (toy) over 7 paths, 8 oracles | 2 timed asks | TOY_OVERHEAD exhibits the gap: transform is not free and not counted as flattening |
| discipline swap pLike <-> npLike, same folded graph | FoldBoundsToy, Run 1718 | graphBits 215 = 15 nodes x 5 + 14 edges x 10 (declared encoding) | 2 timed steps (pLike reach) | agree iff depth <= 2; witness (3,3) separates |
| selection/commuting histories: timed -> static envelope | SelectionToy, Run 1715 | commuting 4 bits (2 bits/atom declared); sensitive envelope 6 bits | commuting 2; sensitive 3 static vs 2 timed | selection cases split by exclusivity premise |
| uniform family lift, per n | UniformFamilyToy, Run 1724 | bitsPerNode n+4; bitsPerEdge 2(n+4); nodes 2^(n+4)-1 | n+2 (timed length) | n = 0 recovers the GB-3 census (15 nodes, 14 edges) |
| two-currency composition (the price seat itself) | TwoCurrencies 1493; TwoCurrencyToy2, Run 1671 | per-coordinate, never summed | per-coordinate, never summed | no scalarization faithful to both orders (core lemma) |
| generable correspondence (corridor -> upstream generable) | UpstreamGenerableToy, Run 1759 | upstream-encoded; reported per declaration in the receipt | upstream fun_prop costs, reported | choice enters only via upstream theorems, reported not hidden |

## 2. What the collation shows (and does not)

- Every measured transform separates cleanly into a bits coordinate
  (description/envelope size) and an actions coordinate (timed steps),
  with no instance requiring a summed figure. The two-currency
  discipline survives contact with five independent receipts.
- The transforms are NOT free, and their prices are not uniform: the
  flattening transform pays +1 static ask at toy scale; the discipline
  swap pays the whole graph encoding (215 bits) to change one reach
  bound; the uniform lift pays exponentially in nodes for a linear
  actions price. "Legal and unbounded" (Fig 14 :147) is accurate:
  legality is proved per toy, cost growth is uncontrolled.
- No row licenses a general-grade price. The actions coordinate at
  general grade stays unpriced (R1/R2/R3 owed, Runs 1575/1695-1697).

## 3. Verdict

LANDED as collation. The table is the yield; no new builds.
Falsifier registered: a banked or future transform whose bits and
actions coordinates cannot be priced independently (a transform where
paying in one currency forcibly spends the other at a fixed rate)
breaks the table's discipline and is recorded as a break, not averaged
away. Reversed by: a general-grade transform receipt whose price
overturns any row's grade.

Strain test: Fig 14 prices reading-transforms as bond-changes; the
rows above are corridor transforms between banked readings/disciplines,
named as such. The fig line governs the class; the receipts govern the
numbers.

No P=NP or P!=NP claim. The kernel is the arbiter. P VS NP: OPEN.
