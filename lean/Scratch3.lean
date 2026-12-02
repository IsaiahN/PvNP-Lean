import LeanReceipts.Statement

-- minimal repro 1: does And.elab work at all here?
example : And True True := And.intro True.intro True.intro

-- minimal repro 2: the And-chain shape
example : And (1 = 1) (And (2 = 2) (3 = 3)) :=
  And.intro rfl (And.intro rfl rfl)

-- minimal repro 3: the EXACT chunk form
example : And (allPat12 16 (14 * 65536) = true) (allPat12 16 (15 * 65536) = true) :=
  And.intro (by rfl) (by rfl)
