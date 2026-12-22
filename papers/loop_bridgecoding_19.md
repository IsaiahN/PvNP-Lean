# Loop bridgecoding_19: arbitrary-coding fuel packaging (uniformity hypothesis + waste-coding refutation) + mod-k uniformity

DECIDES: V3 component 2 (fuel packaging for arbitrary exact
codings): whether pointwise ListExactAt for an arbitrary
coding yields a uniform fuel function, or exactly which
uniformity hypothesis is needed; V3 component 1 (mod-k
uniformity): whether the loop_16 indexSelKCode
list-exactness characterization extends to arbitrary
modulus k in indexSelGenCode/kWayGenCoding.
HOURS: one fuel-packaging pass + one uniformity pass.
PRIOR CASE: loop_bridgecoding_18 (1ac854fc: fuelOf,
progAll_evalT_at_fuelOf, progAll_tmCost_at_fuelOf,
ProgAllBridgeSlot), loop_17 (progAll exists-F),
loop_16 (indexSelKCode mod-3), loop_15 (classification
table), loop_14, loop_11 (indexSelCode parity).
ANALOGUE: constNat threshold (sharp k <= F necessity vs
strict sufficient form); finite-modulus selection as a
dial family.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): Task 1 is ZOOM beyond the progAll
class (arbitrary coding functions stratum; move: name the
uniformity hypothesis, refute its unconditional form).
Task 2 is DIAL-shaped within the indexSelKCode family
(modulus dial k), proved uniform.
STOC: not attempted (provenance unchanged from loop_06).

QUESTION (effect terms): loop_17/18 give progAll an explicit
uniform fuel. For an arbitrary coding (acode-indexed,
ListExactAt pointwise in exists-F form), does a uniform
fuelOf_F : Circ -> Nat (independent of acode and oracle)
exist unconditionally, only under a named hypothesis, or
not at all for some exact codings? And does mod-3 selection
generalize to every modulus k?

DOMAIN CENSUS (actors: `UniformFuelBound` (named
hypothesis: per-circuit bound uniform over acode and
oracle); `fuelOfC` (Classical.choose extraction);
`wasteCoding` (progAll with discarded constNat-acode
prefix); `evalT_constNat_necessity` (sharp threshold);
`indexSelGenCode k` / `kWayGenCoding` (mod-(k+1)
selection); currency: uniform fuels, residues mod (k+1)):

- Uniformity readings: acode-uniform (fuel independent of
  acode) is the strong form refuted below; oracle-uniform
  at fixed acode is inside the named hypothesis.
- Existence readings: with Classical.choice the extracted
  fuelOfC is a function Circ -> Nat; its axioms are the
  standard trio (choice included).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 5 :65-66: `UniformFuelBound` and
`fuelOfC` made ordinary terms; the waste-coding
counterexample is the same test refusing the unconditional
shape. Fig 8 :40-42: no uniform fuel for wasteCoding is a
budget fact (fuel must grow with acode), not
underivability: per-acode fuels exist and are explicit.
Fig 6 :32: loop_18 fuelOf instrument improved to arbitrary
codings under the named hypothesis, not replaced.

## TASK 1 RESULT: fuel packaging disposition (kernel)

Section 44 (new):

- `UniformFuelBound coding` (named hypothesis, exact):
  for every c there is B such that for all acode, O,
  `evalT O B (coding acode c) 0` is the canonical triple
  (bit, lazy count, traceC). This is the uniform-over-
  (acode, oracle) form of loop_17 pointwise exactness.
- `fuelOfC coding hU` (noncomputable, Classical.choose) +
  `fuelOfC_spec`: the extracted bound satisfies the
  canonical triple at fuelOfC for all acode, O.
  Axioms: standard trio (Classical.choice is in the trio;
  #print axioms recorded in kernel note below).
- `coding_tmCost_at_fuelOfC`: under UniformFuelBound,
  `tmCost O (fuelOfC coding hU c) (coding acode c) 0
   = (fuelOfC coding hU c, (evalC O (assign acode) c).2.1)`
  for all acode, O, c. DISCHARGED under the named
  hypothesis (V3 comp.2 conditional form).
- `progAll_uniformFuelBound`: progAll satisfies the
  hypothesis with B = fuelOf (loop_18), so fuelOfC for
  progAll is a working uniform fuel (choice may pick any
  working bound; equality with fuelOf is not claimed).
- `evalT_constNat_necessity` (sharp threshold): success
  of constNat k at fuel F input x forces k <= F and x < F
  (the loop_17 evalT_constNat_at k < F is sufficient, not
  necessary: constNat k succeeds at F = k, input 0).
- `wasteCoding acode c := .comp (progAll acode c)
  (.comp .zero (constNat acode))` and
  `wasteCoding_listExactAt`: list-exact for all acode, O, c
  at fuel max(fuelOf c, acode+2) (prefix is discarded:
  value 0, count 0, trace []; whole payload is progAll's).
- `wasteCoding_no_uniform_fuel` (REFUTATION,
  unconditional acode-uniform form): no
  Ff : Circ -> Nat works for wasteCoding for all acode:
  at c = constT and acode = Ff constT + 1, any successful
  traced evaluation at fuel Ff constT would factor through
  a constNat (Ff constT + 1) triple at that fuel,
  contradicting the sharp necessity (Ff+1 <= Ff false).
- `wasteCoding_not_uniformFuelBound`: corollary.
  So pointwise ListExactAt does NOT imply a uniform fuel
  function in general; UniformFuelBound is exactly the
  extra content. At fixed acode wasteCoding does have a
  fuel (max(fuelOf c, acode+2)); the obstruction is
  acode-uniformity. Oracle-uniformity at fixed acode for
  arbitrary fixed-acode codings is inside the named
  hypothesis (not separately refuted: rfind'-search codes
  are the candidate obstruction class, but their
  pointwise ListExactAt for all oracles already fails in
  the divergent cases; no kernel example is claimed here).

## TASK 2 RESULT: mod-k uniformity (kernel)

Section 45 (new), DIAL-shaped, uniform in k:

- `indexSelGenCode k cc X Y idx`: idx % (k+1) = 0 ->
  lazySel, = 1 -> precSel, >= 2 -> twoStage-choice.
- `indexSelGenCode_listExactAt_iff` (UNIFORM IFF, all k):
  under ExactAt + TraceListEqAt subcodes, list-exact iff
  resid 0, or (resid 1 and (cond false or traceC y = [])),
  or resid >= 2. Proof is the loop_16 mod-3 proof with
  3 replaced by k+1 (residue >= 2 from not-0, not-1 by
  omega on the mod atom); no break at any named k,
  including k = 0 (resid always 0, lazy branch).
- `kWayGenCoding acode k idx` on all Circ +
  `kWayGenCoding_listExactAt_iteC` (node iff, uniform).
- Recovery: `indexSelGenCode_one` (k=1 is loop_11 parity
  indexSelCode, code equality) and `indexSelGenCode_two`
  (k=2 is loop_16 indexSelKCode, code equality).
  DISCHARGED (V3 comp.1): mod-k uniformity holds for
  every k, both selector and full coding forms.

## VERDICT

- V3 comp.2 (arbitrary-coding fuel packaging): DISCHARGED
  under the named UniformFuelBound hypothesis
  (fuelOfC via Classical.choice, tmCost form proved,
  progAll instance proved); REFUTED unconditionally in
  acode-uniform form (wasteCoding: pointwise list-exact
  everywhere, no uniform fuel over acode - kernel
  counterexample + sharp constNat necessity). The
  hypothesis is the exact missing content: a uniform
  bound B(c) over (acode, oracle).
- V3 comp.1 (mod-k uniformity): DISCHARGED uniformly for
  all k (selector iff + coding node iff; k=1/k=2 recover
  loop_11/16 definitionally). Dial move, no
  counterexample at any k.
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: serialized builds via the global build slot
wrapper (owner bridgecoding; one pre-wrapper attempt in
this loop was aborted by a server restart and is
disclosed here: the spliced sections were re-spliced and
rebuilt through the wrapper; no raw lake/lean build was
used after the discipline update):
`lake env lean BridgeCodingShadow.lean` from lean/:
EXIT=0; #print axioms appended for all new theorems
(sections 44-45): standard trio [propext,
Classical.choice, Quot.sound] or subsets; 0 sorryAx.
Sister files read only.

Closures searched: choice extraction and spec transport
(Classical.choose/choose_spec); tmCost unfolding via
evalT_spec; progAll uniform instance from loop_18 fuel;
constNat necessity by induction (comp_append factorization,
succ success guard, sharp k <= F at the succ step);
wasteCoding assembly at max(fuelOf c, acode+2) (constNat/
zero triples discarded by comp assembly, progAll triple
mono); no-uniform proof by factoring a hypothetical
canonical triple at acode = Ff constT + 1 down to the
constNat prefix; mod-k case split (resid 0/1/>=2) uniform
in k with loop_14/15/16 branch theorems; code-equality
recoveries at k=1,2 by mod case splits. Not closed:
oracle-uniformity at fixed acode for arbitrary codings
without UniformFuelBound (candidate rfind'-search
obstructions were not kernel-constructed: pointwise
ListExactAt for all oracles already excludes the
divergent search codes, and a bounded-value argument for
rfind'-free codes is not formalized here); equality of
fuelOfC progAll with fuelOf (choice picks some working
bound); tightness of the +2 waste fuel (any acode+1 or
larger works by the same assembly; sharpness is only at
the necessity threshold used in the refutation);
mod-k uniformity for selector families mixing other
banked branches in resid >= 2 (here resid >= 2 is
uniformly the twoStage-choice branch).
