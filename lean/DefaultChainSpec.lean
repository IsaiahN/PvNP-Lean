import Mathlib.Tactic
import CryptoChainSpec
import HillAssemblySpec
import GgmTreeSpec

/-!
# DefaultChainSpec - THE FORWARD CHAIN ASSEMBLED IN ONE ENVIRONMENT
(the cryptomania default lane's forward-chain assembly; the capstone file)

THE ONE QUESTION: CAN THE THREE LANDED SPECS LIVE IN ONE ENVIRONMENT WITHOUT
COLLISION, AND DOES THE COMPOSED DEFAULT CHAIN - Cryptomania's objects existing
-> NOT PEqNP - go through at the capstone level, with every link cited from a
banked spec rather than reproved, and every spec's toy world inhabited
SIMULTANEOUSLY?

THE THREE SUBSTRATE SPECS (imported, never modified):
- `CryptoChainSpec` (OLEAN 4C0675FA1372B5F2): the OWF -> PRG -> PRF -> PKC
  chain, the four crossings, `composed_default`, `cryptomania_chain`, and the
  toy capstone `cryptoChain_sound_toy`.
- `HillAssemblySpec` (OLEAN 1702D6E85E2364FA): the correspondence face to the
  verified upstream HILL closure, `OWFExists`/`PRGExists`/`PRFExists`,
  `HillCrossing`, `GgmCrossing`, `hill_ggm_chain`, `hill_ggm_landing`, and the
  toy capstone `hillAssembly_sound_toy`.
- `GgmTreeSpec` (OLEAN 17CAD1A89027B8F2): the GGM tree, the hybrid telescope,
  the priced `GgmHybridBound` with its refuter link, and the toy capstone
  `ggmToy_sound`.

THE ONE-ENVIRONMENT LESSON (the barrel-build discipline): a name collision is
invisible per module and surfaces only when all load together. The three specs
share MANY names - `W`, `candInv`, `OneWayToy`, `piTable`, `PRGToy`, `PRFToy`,
`oneWay_toy`, `prg_toy`, `prf_toy` in both `CryptoChain` and `HillAssembly`;
`SpecNegligible`, `SpecIndist`, `SpecPrfSecure`, `CorrespondenceFace` in both
`HillAssembly` and `GgmTree` - but each declaration lives inside its own
namespace, so the barrel resolves every one. No collision was found; nothing
of the banked specs is renamed.

THE TWO-GRADE DISCIPLINE (carried): the formal grade (a FIXED family with
PROVEN average-case inversion hardness) stays formally open; the manufactured
grade is the acceptance layer's object. No theorem here claims P = NP,
P != NP, or that any one-way function, PRG, PRF or public-key scheme exists.
Every crossing is a HYPOTHESIS; the composition proves the chain's SHAPE.

THE HONEST SCOPE: every hypothesis, instance, gap and price is a FILTER on the
receipts, never a claim about SAT, circuits, or the world. The lane is
CONDITIONAL end to end. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace DefaultChain

/-! ### 0. THE ONE-ENVIRONMENT CHECK (the barrel import resolves every shared name) -/

#check @CryptoChain.W
#check @HillAssembly.W
#check @CryptoChain.candInv
#check @HillAssembly.candInv
#check @CryptoChain.OneWayToy
#check @HillAssembly.OneWayToy
#check @CryptoChain.piTable
#check @HillAssembly.piTable
#check @CryptoChain.PRGToy
#check @HillAssembly.PRGToy
#check @CryptoChain.PRFToy
#check @HillAssembly.PRFToy
#check @HillAssembly.SpecNegligible
#check @GgmTree.SpecNegligible
#check @HillAssembly.SpecIndist
#check @GgmTree.SpecIndist
#check @HillAssembly.SpecPrfSecure
#check @GgmTree.SpecPrfSecure
#check @HillAssembly.CorrespondenceFace
#check @GgmTree.CorrespondenceFace

/-! ### 1. THE TWO TOY WORLDS ARE ONE OBJECT

`CryptoChain` and `HillAssembly` independently state the same toy world
(`Fin 16`, the same eight candidate inverters, the same table). Imported
together, the two statements are DEFINITIONALLY the same Prop - the barrel
check that the duplication is harmless. -/

theorem toy_oneWay_face :
    CryptoChain.OneWayToy CryptoChain.piTable ↔
      HillAssembly.OneWayToy HillAssembly.piTable := Iff.rfl

theorem toy_prg_face :
    CryptoChain.PRGToy (fun x => (x, x + 3)) (2, 2) ↔
      HillAssembly.PRGToy (fun x => (x, x + 3)) (2, 2) := Iff.rfl

theorem toy_prf_face :
    CryptoChain.PRFToy (fun k _ => k) ↔ HillAssembly.PRFToy (fun k _ => k) :=
  Iff.rfl

/-- The toy one-way instance, inhabited through BOTH specs' proofs - the two
statements are the same proposition, so each proof proves the other. -/
theorem oneWay_toy_both :
    CryptoChain.OneWayToy CryptoChain.piTable ∧
      HillAssembly.OneWayToy HillAssembly.piTable :=
  ⟨toy_oneWay_face.mpr HillAssembly.oneWay_toy, HillAssembly.oneWay_toy⟩

/-! ### 2. THE COMPOSED DEFAULT CHAIN

The chain's links are the banked specs' theorems: HILL and GGM are
`HillAssembly.hill_ggm_chain`'s hypotheses, the default link (OWF existence ->
NOT PEqNP) is a stated crossing, and the four-crossing composition is
`CryptoChain.cryptomania_chain`. Nothing is reproved. -/

/-- **THE COMPOSED CHAIN (HILL + GGM + default):** from the HILL crossing, the
GGM crossing, the default link and a one-way function, a pseudorandom function
family exists AND the decision classes do not collapse. -/
theorem default_chain
    (PEqNP : Prop)
    (hHill : HillAssembly.HillCrossing) (hGgm : HillAssembly.GgmCrossing)
    (hOS : HillAssembly.OWFExists → ¬ PEqNP)
    (hOWF : HillAssembly.OWFExists) :
    HillAssembly.PRFExists ∧ ¬ PEqNP :=
  ⟨HillAssembly.hill_ggm_chain hHill hGgm hOWF, hOS hOWF⟩

/-- **THE CHAIN'S PURE PROPOSITIONAL SHAPE, over ABSTRACT existence props:**
no spec predicate is mentioned, so no noncomputable definition is in the
statement. This is the grade-separated companion of `default_chain` - the
corridor's own composition, [propext, Quot.sound] or cleaner - where
`default_chain` carries the upstream-facing consumption grade inherited from
`HillAssemblySpec`'s existence predicates. -/
theorem default_chain_abstract
    (OWFExists PRGExists PRFExists PKCExists PEqNP : Prop)
    (hHill : OWFExists → PRGExists) (hGgm : PRGExists → PRFExists)
    (hPK : PRFExists → PKCExists) (hOS : OWFExists → ¬ PEqNP)
    (hOWF : OWFExists) : PRFExists ∧ PKCExists ∧ ¬ PEqNP :=
  CryptoChain.cryptomania_chain OWFExists PRGExists PRFExists PKCExists PEqNP
    hHill hGgm hPK hOS hOWF

/-- **THE FULL ASSEMBLY through `CryptoChainSpec`'s four-crossing theorem:**
HILL and GGM supply the forward chain's OWF -> PRG -> PRF links, the PKC entry
stays an explicit hypothesis (`hPK`), and the default link lands in ¬ PEqNP.
This is `CryptoChain.cryptomania_chain` instantiated at the assembly's
existence objects - the composition proved once in the banked spec, consumed
here. -/
theorem default_chain_full
    (PKCExists PEqNP : Prop)
    (hHill : HillAssembly.HillCrossing) (hGgm : HillAssembly.GgmCrossing)
    (hPK : HillAssembly.PRFExists → PKCExists)
    (hOS : HillAssembly.OWFExists → ¬ PEqNP)
    (hOWF : HillAssembly.OWFExists) :
    HillAssembly.PRFExists ∧ PKCExists ∧ ¬ PEqNP :=
  CryptoChain.cryptomania_chain HillAssembly.OWFExists HillAssembly.PRGExists
    HillAssembly.PRFExists PKCExists PEqNP hHill hGgm hPK hOS hOWF

/-- The default conclusion on its own: the chain's separation component. -/
theorem default_not_pEqNP
    (PEqNP : Prop)
    (hHill : HillAssembly.HillCrossing) (hGgm : HillAssembly.GgmCrossing)
    (hOS : HillAssembly.OWFExists → ¬ PEqNP)
    (hOWF : HillAssembly.OWFExists) :
    ¬ PEqNP :=
  (default_chain PEqNP hHill hGgm hOS hOWF).2

/-- The intermediate landing: from a one-way function, both the PRG and the PRF
exist under the two atoms (`HillAssembly.hill_ggm_landing`, cited). -/
theorem landing
    (hHill : HillAssembly.HillCrossing) (hGgm : HillAssembly.GgmCrossing)
    (hOWF : HillAssembly.OWFExists) :
    HillAssembly.PRGExists ∧ HillAssembly.PRFExists :=
  HillAssembly.hill_ggm_landing hHill hGgm hOWF

/-! ### 3. WHAT STAYED PRICED

The GGM tree's heavy face stays a price, never a silent assumption: the chain
consumes the GGM CROSSING, and the tree-level bound is refutable by its
pre-registered refuter (GgmTree's proved link). -/

/-- **THE GGM PRICE IS FALSIFIABLE:** an exhibited `GgmHybridBoundRefuter`
refutes `GgmHybridBound` - so the GGM link's price and its negative are on the
same statement, and the chain's GGM hypothesis is never faked by the bound. -/
theorem ggm_price_refutable (h : GgmTree.GgmHybridBoundRefuter) :
    ¬ GgmTree.GgmHybridBound :=
  GgmTree.refuter_refutes h

/-- The two correspondence faces (the upstream interface) hold in one
environment: every spec predicate is definitionally the upstream predicate. -/
theorem correspondence_all :
    HillAssembly.CorrespondenceFace ∧ GgmTree.CorrespondenceFace :=
  ⟨HillAssembly.correspondenceFace, GgmTree.correspondenceFace⟩

/-! ### 4. THE FULL CAPSTONE (the BridgeSpec pattern)

The toy instance of EVERY spec, inhabited SIMULTANEOUSLY in one statement: the
specification is non-vacuous at toy scale across the whole chain. It certifies
the SPECIFICATION (each real-instance proof is a priced extension of a stated
crossing whose toy shape is inhabited), never the real crossings: the filters
remain filters. -/

/-- The whole chain's toy-world consistency: CryptoChain's four toy instances,
HillAssembly's three, and GgmTree's toy tree soundness, all at once. -/
def DefaultChainSound : Prop :=
  CryptoChain.CryptoChainSound ∧
  HillAssembly.HillAssemblySound ∧
  GgmTree.GgmToySound

/-- The capstone, proved by the three specs' capstone theorems, cited. -/
theorem defaultChain_sound_toy : DefaultChainSound :=
  ⟨CryptoChain.cryptoChain_sound_toy, HillAssembly.hillAssembly_sound_toy,
    GgmTree.ggmToy_sound⟩

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: the face-agreement theorems are `Iff.rfl` at identical
definitions (empty or [propext]); the chain theorems are propositional
compositions of the specs' own theorems and inherit exactly their cited
theorems' profiles; the capstone conjoins the three toy capstones and inherits
the union of their profiles. The corridor's own theorems must stay
[propext, Quot.sound] or cleaner; the upstream-facing consumption is reported
at the allowlist grade INHERITED, never merged. Any Classical.choice delta is
named below from the import it comes through. -/

#print axioms toy_oneWay_face
#print axioms toy_prg_face
#print axioms toy_prf_face
#print axioms oneWay_toy_both
#print axioms default_chain
#print axioms default_chain_abstract
#print axioms default_chain_full
#print axioms default_not_pEqNP
#print axioms landing
#print axioms ggm_price_refutable
#print axioms correspondence_all
#print axioms defaultChain_sound_toy

#check @DefaultChainSound

end DefaultChain
