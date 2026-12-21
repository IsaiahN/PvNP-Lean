# WATSON loop — the two SlotIIAtom sub-gaps (run after v4, d993ec54)

QUESTION: For each remaining sub-gap in `lean/SlotIIAtom.lean` (v4) — (D1) clause 3 at
TM-transition grade, (D2) existence of a `CodeBarrierSlot` — what instruction follows:
search more inside the closure, import/build from outside, or a new technique is owed?
Effect terms: D1 misread as missing math wastes budget on invention; read as missing
import, budget goes to porting. D2 misread as absent closes a live atom; misread as
present-but-unfound keeps searching a closure that may not contain it.

DOMAIN CENSUS: R arity 2 (a definition face and an existence face over the same slot
object), symmetry asymmetric (definitions are ours to mint or import; existence is
the ground's), scale = project-closure vs world-closure.
- D1 TM-transition port: actors TM transition systems, oracle tapes, clocks;
  currency formalization effort; anchor Mathlib `TuringMachine`/`PartrecCode` plus
  outside frameworks (Coq TM programming).
- D2 CodeBarrierSlot existence: actors barrier-evading techniques over all PPT codes;
  currency class strength against uniformity; anchor Williams NEXP not in ACC0.
Dependency order: D1 before D2 (existence cannot be tested at TM grade before the
predicates exist at TM grade); D2 at behavior grade (§10) is independent of D1.

TETHER (primary, verbatim from `docs/01-FOUNDATIONS/03-FIGURES_TEXT.md`, IsaiahN/tether, read this loop):
- Fig 6 :21 "MINT composes inside the closure and can never add an atom." -> D2's atom cannot be minted by rearranging §9/§10 parts.
- Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." -> D1 needs an import (outside formalization assets); D2 needs contact with a differing closure (a technique from a frame we do not hold).
- Fig 6 :29 "inward: is our representation adequate to hold it? The instrument extends access." / :30 "outward: does another frame already hold it? Cast it in effect terms." -> the two tracks for D2, run separately.
- Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." -> more rooms searching the same opened sources will not close D2.
- Fig 8 :39 "So a search that finds nothing is never a proof of absence." -> RUN 1551/1570/1607 not-found verdicts do not close D2.
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
Triangulation: D1 verdict rests on Fig 8 :40-42 plus Fig 6 :23 (different quantities: budget logic vs wall movement). D2 verdict rests on Fig 6 :21/:23 plus Fig 8 :39 plus Fig 9 :44. Mark triangulated on both, with the caveat that all three figures concern closure/search and share that evidence pool.

WORLD (secondary, each source opened and read this loop):
- Mathematics/Coq formalization: Gäher and Kunze, ITP 2021 (Dagstuhl page read): "We mechanise the Cook-Levin theorem... We use the call-by-value λ-calculus L as the model of computation to formalise time complexity... this is the first result in computational complexity theory that has been mechanised with respect to any concrete computational model." Prediction: mechanising complexity chooses a tractable model (L, not TM transitions); our §9 behavior-function choice is the same move. Corroborates: D1 is unreachable-at-budget, remedy is build/import, and model choice is a legitimate design instrument.
- Mathlib survey (Knowen node 36711, read this loop): "Mathlib formalizes oracles only in computability theory, with no resource bounds and no oracle Turing machines... Mathlib has no time-bounded oracle machines, Cook reductions or relativized classes such as P^O." Prediction: D1's gap is a missing import into Mathlib, not missing mathematics. Corroborates D1 classification.
- Physics: Royal Swedish Academy press release, Nobel Prize in Physics 2013 (read this loop): "for the theoretical discovery of a mechanism... which recently was confirmed through the discovery of the predicted fundamental particle, by the ATLAS and CMS experiments" and "In 1964, they proposed the theory... In 2012, their ideas were confirmed by the discovery of a Higgs particle." Prediction of the naive Higgs analogy: a guaranteeing theory makes detection a budget problem. Conflict reported: D2 has no guaranteeing theory, so the analogy fails at exactly that joint; the disagreement is a domain misidentification, not evidence about D2. Figures stand.
- Engineering: CompCert project page (Inria, read this loop): "a mathematical, machine-checked proof that the generated executable code behaves exactly as prescribed," release history 2007-2026, qualification described as "a huge effort." Prediction: full-fidelity formalization ports are buildable and priced in sustained effort, not in truth. Corroborates D1 buildable; prices the TM-transition grade as the expensive version of §9, not the only version.

VERDICT (from the figures), per domain, never averaged:
- D1 TM-transition clause 3: unreachable-at-budget (Fig 8 :41-42). Instruction: import and build; more search inside Mathlib will not add oracle machines (Fig 8 :32). Cost if wrong: budget spent porting transitions that a behavior model already carries; undoable: yes, additive definitions. Reversed by: Mathlib gaining clocked oracle machines (then import closes it), or a proof that TM transitions cannot carry the §9 behavior functions.
- D2 CodeBarrierSlot existence: horn unknown. SEARCHED (Fig 9 first question): yes, RUN 1551 analogues, RUN 1570 barrier-route kills, RUN 1607 opened sources; nothing at grade. INWARD: done to behavior grade (§10 reduction to `CodeBarrierSlot` over `Nat.Partrec.Code × Nat`); next inward step depends on D1. OUTWARD: import request named: a frame holding a non-natural, non-relativizing, non-algebrizing technique at general-circuit grade; nearest held import is Williams (all three evasions at ACC0 grade), shadow test fails on the class-strength coordinate. Cost if wrong: searching a closure without the atom wastes budget; declaring absence closes a live atom (Fig 8 :39 forbids). Undoable: yes, both directions. Reversed by: a kernel-checked `CodeBarrierSlot`, or an impossibility proof over codes.

Closures searched this loop: Tether figures 6, 8, 9 text (canonical extract); Coq mechanisation literature (ITP 2021 page); Mathlib computability coverage (Knowen/Mathlib docs); physics detection precedent (Nobel 2013 release); engineering formalization precedent (CompCert). Closures named from the record, not re-searched this loop: RUN 1551, RUN 1570, RUN 1607 rooms.

Scope: no P=NP or P≠NP claim; no circuit lower bound attempted or banked. The kernel is the arbiter.
