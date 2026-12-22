import SlotIIAtom

/-!
# Frontier lockstep shadow 2 (B3a): whole-repo v4.37 measurement bindings

CONDITIONAL mathematics only. No P=NP claim, no P!=NP claim, no
circuit lower bound claim of our own. This file is new rather
than an append to `FrontierLockstepShadow.lean` because that
file is loop_frontierlockstep_01's closed record (the
SlotIIAtom plus ThrCheck leg); this file binds
loop_frontierlockstep_02's whole-repo measurement outcomes.
It imports `SlotIIAtom` only and compiles at the repo's
current v4.36.0 pins, standalone. The measured outcomes
themselves live in the scratch logs and in
`papers/loop_frontierlockstep_02.md`; nothing below asserts
a v4.37.0 compile result in Lean.

Measured at v4.37.0 in scratch (loop_02 record, quoted
there): green oleans for 22 top-level repo modules plus the
LeanReceipts root and 37 LeanReceipts subtree modules;
genuine bump breakage in HillAssemblySpec (two PaperLib
imports whose modules do not exist in PaperLib v4.37.0),
cascading to AcceptMatingSpec and ArityAcceptSpec;
pre-existing reds at both pin sets in B1.lean:12 and
BridgeTransferShadow.lean:3260 (spot-checked EXIT=1 at
v4.36.0); the remainder UNMEASURED (top-level 75, subtree
541, scripts 20), never claimed green.
-/

namespace FrontierLockstep2Shadow

open SlotIIAtom

/-! ## 1. Gating names, bound as data -/

/-- The two PaperLib module names whose absence in PaperLib
v4.37.0 breaks HillAssemblySpec at the bumped pins (green at
v4.36.0, spot-checked in loop_02). -/
def hillGenuineBadImports : List String :=
  [ "PaperLib.Computability.Complexity.HardcoreLemma",
    "PaperLib.Computability.Complexity.StatisticalDifference" ]

theorem hillGenuineBadImports_length :
    hillGenuineBadImports.length = 2 := rfl

/-- Files importing HillAssemblySpec, red only by cascade. -/
def hillCascadeFiles : List String :=
  [ "AcceptMatingSpec.lean", "ArityAcceptSpec.lean" ]

theorem hillCascadeFiles_length :
    hillCascadeFiles.length = 2 := rfl

/-- Pre-existing reds at HEAD (fail at both pin sets; file,
line). B1.lean:12 is the rfl-against-conjunction probe;
BridgeTransferShadow.lean:3260 is the unsolved-goals proof
site in b1_lazy_tmCost_at_leakZeroAt. -/
def preexistingReds : List (String × Nat) :=
  [ ("B1.lean", 12), ("BridgeTransferShadow.lean", 3260) ]

theorem preexistingReds_length : preexistingReds.length = 2 := rfl

/-! ## 2. Measured counts (loop_02, scratch oleans) -/

/-- Top-level repo modules with v4.37.0 oleans in scratch
(phase 1), excluding the LeanReceipts root module. -/
def measuredGreenTop : Nat := 22

/-- LeanReceipts subtree modules with v4.37.0 oleans. -/
def measuredGreenSubtree : Nat := 37

/-- Top-level modules unmeasured at v4.37.0 (75 of 103; the
rest are 23 green incl. root, 3 genuine-red, 2 pre-existing). -/
def unmeasuredTop : Nat := 75

/-- LeanReceipts subtree modules unmeasured at v4.37.0
(541 of 578). -/
def unmeasuredSubtree : Nat := 541

/-- Scripts unmeasured at v4.37.0 (20 of 20). -/
def unmeasuredScripts : Nat := 20

theorem top_accounting :
    measuredGreenTop + 1 + hillCascadeFiles.length + 1
      + preexistingReds.length + unmeasuredTop = 103 := rfl

/-! ## 3. Bump gate as a named hypothesis -/

/-- The three bump gates, bound as named hypothesis fields:
the HillAssemblySpec import leg resolves at v4.37.0, the
pre-existing reds are fixed or waived, and the unmeasured
remainder is covered or waived. No inhabitation claimed. -/
structure BumpGateHyp (hillOk preexistingHandled unmeasuredCovered : Prop) : Prop where
  hill : hillOk
  preexisting : preexistingHandled
  unmeasured : unmeasuredCovered

/-- CONDITIONAL derivation: bump ready only from all three
named legs. -/
theorem bump_ready_of_gate {hillOk preexistingHandled unmeasuredCovered : Prop}
    (H : BumpGateHyp hillOk preexistingHandled unmeasuredCovered) :
    hillOk ∧ preexistingHandled ∧ unmeasuredCovered :=
  ⟨H.hill, H.preexisting, H.unmeasured⟩

/-- CONDITIONAL derivation: the genuine Hill leg alone blocks
the bump while it is unresolved. -/
theorem bump_blocked_of_hill {hillOk preexistingHandled unmeasuredCovered : Prop}
    (H : BumpGateHyp hillOk preexistingHandled unmeasuredCovered)
    (h : ¬ hillOk) : False :=
  h H.hill

/-! ## 4. SlotIIAtom dependence, checked -/

/-- The slot cost order is reflexive (SlotIIAtom), restated so
this file's import is a checked use, not a vacuous one. -/
theorem costLe_self (c : Cost) : SlotIIAtom.costLe c c :=
  SlotIIAtom.costLe_refl c

#print axioms hillGenuineBadImports_length
#print axioms bump_ready_of_gate
#print axioms bump_blocked_of_hill
#print axioms costLe_self

end FrontierLockstep2Shadow
