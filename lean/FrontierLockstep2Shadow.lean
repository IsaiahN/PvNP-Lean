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

/-! ## 5. R1 resolution record (loop_frontierlockstep_04)

The two modules of section 1 were deleted upstream (0 hits
in PaperLib v4.37.0 whole tree, TauCeti, and CslibFrontier;
loop_04 record quotes the searches). The scratch-verified
winner resolution is local vendoring of the v4.36.0 files:
HillHardcoreLocal (whole HardcoreLemma, namespace
preserved) builds unchanged at v4.37.0, and
HillStatisticalLocal (StatisticalDifference trimmed of the
two polarize theorems Hill does not use) builds after the
trim; with HillAssemblySpec's two import lines pointed at
the local modules, HillAssemblySpec and both cascades build
at v4.37.0 in scratch (EXIT=0, loop_04 record). UNAPPLIED in
the repo in loop_04; applied at bump time by main-session
decision. The data below binds the resolution shape only. -/

/-- Vendored local module names of the R1 winner. -/
def hillVendoredModules : List String :=
  [ "HillHardcoreLocal", "HillStatisticalLocal" ]

theorem hillVendoredModules_length :
    hillVendoredModules.length = 2 := rfl

/-- Vendored line counts: HardcoreLemma whole file (1474)
plus StatisticalDifference trimmed to line 345 plus
namespace ends (349). -/
def hillVendoredLines : Nat := 1474 + 349

theorem hillVendoredLines_eq : hillVendoredLines = 1823 := rfl

/-- CONDITIONAL derivation: if the vendored Hill leg holds
(the scratch-verified resolution), the R1 gate of section 3
is discharged on its Hill field. Hypothesis composition
only; no repo inhabitation claimed in loop_04. -/
theorem hill_gate_of_vendored {hillOk preexistingHandled unmeasuredCovered : Prop}
    (H : BumpGateHyp hillOk preexistingHandled unmeasuredCovered)
    (h : hillOk) :
    preexistingHandled ∧ unmeasuredCovered :=
  ⟨H.preexisting, H.unmeasured⟩

#print axioms hillVendoredModules_length
#print axioms hillVendoredLines_eq
#print axioms hill_gate_of_vendored
#print axioms hillGenuineBadImports_length
#print axioms bump_ready_of_gate
#print axioms bump_blocked_of_hill
#print axioms costLe_self

end FrontierLockstep2Shadow
