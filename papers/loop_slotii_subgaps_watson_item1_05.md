# WATSON loop item1_05 - V3 clocked subclass retest (after item1_04, shadow EXIT=0)

QUESTION: Under a stated subclass restriction (global fuel,
quantifiers over subclass members only), which candidates pass,
and is the restriction doing real work or re-labelling the pump?
Effect terms: subclass passes by excluding pump codes are real
only if the subclass is independently motivated (a clock/size
bound an algorithm class would actually carry). A list tailored
to exclude pumps is the V1 engineered clock in other clothes;
the loop prices both.

DOMAIN CENSUS (per variant, never averaged):
- D1 V3 conditional pump: actors subclass membership of pumpCode
  family; currency inclusion versus exclusion; anchor
  `v3_pump_imp`.
- D2 V3 toy inhabitant: actors finite list size<=2 inputs 0/1,
  `rfind'(query)`; currency list membership; anchor
  `engineeredSubclassV3`, `subListV3_all_ok`.
- D3 candidate spectra in subclasses: actors prec and pair codes
  at size>=3 boundary; currency code size against guard caps;
  anchor `spec_clock5_prec_pump` for the size-3 boundary.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03/04. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidatePhaseShadow.lean` spectra (kernel-checked in
  item1_03, relied on here): prec(query,query) size 3 attains
  (5,3) empty at clock 5. Prediction: any V3 subclass with
  size<=3 and input>=1 imports that pump at fuel 5; subclasses
  capped at size<=2 avoid both pumps. Corroborated by the
  inhabitant's size cap and by C2/C1 verdicts below.
- RUN 1617 line (read item1_03): class restriction is a
  SPEC-CHANGE against the ALL PPT universal of RUN 1607.
  Prediction: every V3 PASS is scoped toy. Kept on every verdict.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped, per variant):
- SIMULTANEOUS and V1/V2: unchanged from item1_03/04.
- V3 conditional pump kernel (`v3_pump_imp` needs the pump family
  inside the subclass; `v3_zero_imp` covers fuel 0). Toy
  inhabitant kernel-checked: fuel 5, subclass size<=2 inputs
  0/1, point (5,2), universal by kernel list decide.
- C1 PASS-TOY (size<=2, input 0). C2 PASS-TOY (size<=2, inputs<=1;
  pumps are size>=3). C3 PASS iff q*<=2; FAIL by guard cap for
  q*>=3 at size<=2; UNKNOWN intermediate subclasses (named
  experiment). C4 UNKNOWN (named fuel-6 subclass spectrum
  experiment). C5 UNKNOWN leaning FAIL (named fuel-2 spectrum
  experiment). C6 UNKNOWN kernel at size<=4/input0/fuel7 (named
  all-decide experiment); its size<=2/fuel5 analogue is the
  kernel inhabitant. T1 FAIL kernel. T3 scoped PASS-TOY only
  inside guard caps. T4 FAIL natural subclasses, PASS-TOY only
  crafted singleton lists.
- Phase retest summary before the coverage pivot: every variant
  admits machine-computed TOY inhabitants by construction
  (engineered clock, staged fuels, finite subclass list), and
  every natural-form spectrum gap except clock 3 is closed by a
  pump (pair at clock 4, prec at clock 5). The pivot question for
  loops item1_06+ is therefore sharp: is pump-attainability at
  the breaking clock derivable from machine-grounding plus code
  richness, or is it an extra axiom the toys evade by design?
Shadow: `lake env lean CandidatePhaseShadow.lean` EXIT=0, 0 sorryAx
(exact command, this loop). Design/shadow only: no existence
claimed, no P=NP or P!=NP claim, no circuit lower bound. V3 is a
SPEC-CHANGE (class restriction) wherever it passes.

Closures searched: V3 form, subclass spectra at sizes 2-3.
Not searched this loop: coverage schema (next loop), TM2 spectra.
