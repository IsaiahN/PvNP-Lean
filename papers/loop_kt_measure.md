# Loop: the Kt-specific measure (Kt-random sequences)

Run: WATSON-Tether loop, recursive narrowing. Read-only. Scope: at most 3 web searches.

## QUESTION

Does the Kt-specific measure [Kt-random sequences] exist as an instrument that can bite on
meta-complexity, or does it collapse into the class readings already fixed by EXP-completeness
(the Run 1488 finding: resource-bounded measure trivial for the MKtP import)?

## TETHER

From `watson/FIGURES_TEXT.md`:

- Fig 1 :27 -- "They are frame-internal. A frame cannot score itself with a quantity it also produces."
- Fig 14 :90-91 -- "A frame cannot score itself with a quantity it also produces. (Fig 1 :27.) The time-instrument reads the web through the sequence it itself produces, and scores the web by the sequence's cost: the projection reads its own artifact back as the web's property."
- Fig 14 :53 -- "The definitions' cross-references are the reading's vocabulary, not the construction's parts: description is not composition."
- Fig 3 :114 -- "Which is the bound that would bite at the middle of Figure 3's chain. Whether it is what breaks there is not yet measured, because a link below a break cannot be read."

Per-object application: the object is the Kt measure. Its reading is a bit-price on a
description (program length plus log run time), i.e. a cost-ordering reading (Fig 14 :11-15),
which discards the branching and re-admits it as fan-out. It is a reading of a price the frame
itself computes, so by Fig 1 :27 it cannot be the frame's own score. Nothing in the figures
makes it a set-measure over a class independent of the machine that produces Kt.

## WORLD

Searched (3 queries, exactly the named terms): "Kt-random sequences Kt measure";
"Michel Paulusma Kt measure Martin-Löf randomness"; "Bienvenu Kt measure MKtP resource-bounded".

What the searches actually returned, and what I read:

- Levin's Kt is defined as Kt(x) = min{|p| + log t : U(p) = x in t steps} (R. de Haan,
  "Meta Complexity" lecture notes, Univ. of Amsterdam, 2025; same definition in
  "Computational Complexity" lecture 13, 2024).
- MKtP is EXP-complete under non-uniform polynomial-time reductions (Allender et al. line,
  as quoted in "Bounded Relativization", CCC 2023, citing [5]); worst-case Kt is EXP-hard
  (Ren-Santhanam, CCC 2021, citing ABK+06).
- Average-case hardness of Kt is tied to one-way functions: "There is a one-way function if
  and only if Kt is bounded-error hard on average" (Ren-Santhanam, CCC 2021, Theorem 1.4);
  and MKtP not in AvgP BPP iff EXP =/= BPP (Liu-Pass, eprint 2021/535).
- The first two queries returned Kurtz-randomness / Martin-Löf invariance papers (e.g. Wang's
  invariance characterizations, JUCS 1997) -- these are about Kurtz and ML randomness, NOT
  the Kt measure. No Michel-Paulusma or Bienvenu result on a Kt measure was reached.

So within the 3-search scope: every Kt result I saw is a statement about the decision
problem MKtP or about Kt as an average-case hardness object, i.e. a class reading. I saw no
measure-theoretic theorem -- no Kt-martingale, no Kt-null cover, no Kt-random class with a
non-trivial per-object reading -- beyond those class readings.

## VERDICT

The "Kt measure" is not (in what I read) a Lutz-style resource-bounded measure; it is the
effective measure one would try to derive from Levin's Kt price, and the only Kt facts that
survived the search are about MKtP: EXP-complete, EXP-hard in the worst case, and
average-case-equivalent to one-way functions / EXP vs BPP. Those are exactly class readings
fixed by EXP-completeness, which is the Run 1488 triviality: Kt never enters the measure
argument. On the Tether side, a Kt-based measure reads a quantity the frame itself produces,
so it cannot score that frame (Fig 1 :27, Fig 14 :91); the cross-references in its definition
are vocabulary, not construction (Fig 14 :53). Whether such a measure could bite at the
middle of the chain is "not yet measured" (Fig 3 :114), and within this scope it has no bite
on meta-complexity beyond what EXP-completeness already fixes. Status per object:

- Kt as a decision problem (MKtP): HELD -- EXP-complete, class reading.
- Kt-specific measure [Kt-random sequences]: GAP -- the searches did not reach the
  Michel-Paulusma/Bienvenu line, so I can neither claim it HELD nor call it UNREACHABLE.
  It remains OWED, and this loop did not close it.

No P=NP or P!=NP claim is made; no lower bound against any circuit class is attempted.

## SOURCES

Read:
- C:\Users\Admin\Desktop\decode\watson\FIGURES_TEXT.md (Fig 1, 3, 14)
- R. de Haan, "Meta Complexity", lecture 1, Univ. of Amsterdam, 2 June 2025 (Kt definition).
- R. de Haan, "Computational Complexity", lecture 13, 23 May 2024 (Kt, MKtP).
- "Bounded Relativization", CCC 2023 (MKtP EXP-complete; Kt approximation oracle).
- H. Ren, R. Santhanam, "Hardness of KT Characterizes Parallel Cryptography", CCC 2021
  (Kt average-case hardness iff OWFs, Theorem 1.4; worst-case EXP-hardness).
- Y. Liu, R. Pass, "On the Possibility of Basing Cryptography on EXP =/= BPP", eprint
  2021/535 (MKtP average-case, EXP vs BPP).
- I. C. Oliveira, "Randomness and Intractability in Kolmogorov Complexity", ICALP 2019
  (rKt, MKtP; Kt vs rKt).
- Y. Wang, invariance characterizations of random sequences, JUCS 1997 (Kurtz/ML, NOT Kt;
  cited only to mark what the search returned).

Not reached (honest gap): Michel-Paulusma; Bienvenu on Kt; any Kt-martingale or
Kt-null-cover paper.
