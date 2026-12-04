import LeanReceipts.Block5w
import Mathlib.Tactic

namespace P5ZF
open B5C B5J B5L B5W

def tip8_2 : List Bool := [true, false, true, false, false, true, false, false]
def A8_2 : List (List Bool) := cert8_2 ++ [tip8_2]
def ons8_2 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false],
    [true, false, true, false, false, true, false, false]]
def offl8_2 : List (List Bool) :=
    [[false, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false]]

theorem honsA8_2a : ∀ a ∈ ons8_2, a ∈ A8_2 ∧ satOfBits a = true := by
  simp [ons8_2, A8_2, cert8_2, tip8_2, satOfBits]

theorem hofflA8_2a : ∀ o ∈ offl8_2, o ∈ A8_2 ∧ satOfBits o = false := by
  simp [offl8_2, A8_2, cert8_2, tip8_2, satOfBits]

theorem honsA8_2 : ∀ a ∈ ons8_2, a ∈ A8_2 ∧ satOfBits a = true := by
  decide

theorem hofflA8_2 : ∀ o ∈ offl8_2, o ∈ A8_2 ∧ satOfBits o = false := by
  decide

def hcT8_2 : List Lit :=
    [Lit.one, Lit.any, Lit.zero, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any]

theorem hcT8_2_nmem : hcT8_2 ∉ heads8_2 := by
  simp [hcT8_2, heads8_2]



end P5ZF
