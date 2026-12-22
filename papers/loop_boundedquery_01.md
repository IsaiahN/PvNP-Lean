# Loop boundedquery_01: bounded-query bibliography verification and mapping to SQ and PROD

DECIDES: for each of the five user-supplied bounded-query items, whether it was
actually opened in this room, what its exact statements are where opened, and
exactly which named open term of Target SQ (squared) or Target PROD (product)
it feeds. No item is cited as proved upstream evidence for either target.
HOURS: one clone grep and read pass, three remote text fetches (cslib-frontier
PR 2065, TauCeti PR 44631 plus its Evaln.lean raw file, EvalnRegBound.lean raw
file), two landing-page fetches (Springer book page, IEEE CSDL page), one
CLRS solutions landing fetch, and the local target records loop_collapse_30
and the SlotIIAtom OCode definition.
PRIOR CASE: loop_collapse_30 (stopIdx telescope and Env5sharp nested bound
banked kernel), loop_sqbound_21 to _23 and loop_clockfreephi_08 as cited in
the sister files read-only (SquaredBoundShadow, BothCollapseShadow,
ClockFreePhiShadow untouched in this room).
ANALOGUE: loop_frontierport_01 (clone at 4e305867, conditional binding
precedent). It corroborates the records-only discipline used here; it is not
evidence for any bounded-query statement.
LIMIT: no P=NP claim, no P!=NP claim, no lower bound claim of ours. External
theorems are conditional-cited only, through the exact quotes below.

CLASSIFICATION vs P VS NP scope label: P VS NP VERDICT chain support item
(bounded-query bibliography for SQ and PROD). This record verifies sources
and maps them; it decides no verdict item and closes no target term.

QUESTION (effect terms): the two targets are query-count inequalities.
Target SQ: empty-oracle query count below the gadget count at fuel k squared
(sqbound frontier in SquaredBoundShadow: straight-line and path-pair cases
banked, general frontier solving open). Target PROD: empty-oracle query count
below altQ(d) at clock K = 3d+4 (Psi-v5 and Env5sharp in BothCollapseShadow
and ClockFreePhiShadow: nested-rfind telescope banked in loop_collapse_30,
general forall-codes form open). The five items each propose a different
accounting of oracle use. The question is which notion matches ours: our
second component is a query count (SlotIIAtom `OEvalnQ` returns
`(output, queries)`), TauCeti's second component is a maximum queried
address plus one, EvalnRegBound bounds register values and steps for plain
Mathlib evaln with no oracle at all, and the cslib-frontier bounded-query
module bounds a request list length for polynomial-time oracle programs.

DOMAIN CENSUS (actors: one clone at a pinned commit, three remote files or
pages, two landing pages, two local target records; currencies: opened text
only, with fetch failures recorded as failures):
- Clone: C:\Users\Admin\Desktop\decode\cslib-frontier-latest, HEAD
  4e3058677529fddd9cbef66184387b976c00e4b0 (origin
  cslib-community/cslib-frontier), searched by filename (`git ls-files`)
  and read at two files.
- Remote opened text: cslib-frontier PR 2065 page, TauCeti PR 44631 page,
  TauCeti `TauCeti/Computability/SingleOracle/Evaln.lean` raw text,
  Formalized-Agent-Foundations `EvalnRegBound.lean` raw text, Springer book
  landing page, IEEE CSDL landing page, walkccc CLRS 17.3 page.
- Local read-only: SlotIIAtom.lean lines 473 to 506 (OCode and OEvalnQ),
  papers/loop_collapse_30.md (stopIdx telescope), ClockFreePhiShadow
  PhiAssembly lines 6361 to 6509 (grep-level), BothCollapseShadow altQ
  lines 1229 to 1353 (grep-level).
- Not opened: the Gasarch 1991 survey PDF and the Gasarch-Martin book PDF
  (EXISTS-NOT-OPENED, see item 4).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies the direct-import hope for every item;
the opened EvalnRegBound and TauCeti files are the worse instruments already
returning something (register and address bounds), improved here into priced
mapping verdicts rather than ported. Fig 8 :40-42 separates the failures: the
missing BoundedOracle module is a budget fact about this clone at this pin
(remedy: more search of other pins or branches, not a claim of absence in
principle); the FQ definition is unreachable at this fetch budget (PDF fetch
failed), so its content is not used. Fig 5 :65-66 licenses binding the
comparison as ordinary named terms in the mapping table (use, rfWindowBound,
stopIdx, altQ) so a sister room can refuse or discharge each row by name.
No lean skeleton is created: the ordinary terms already exist in the opened
sources and in SlotIIAtom, and a new file would only re-label them.

## WORLD (sources actually opened in this room, quoted)

### Item 1a. cslib-frontier BoundedOracle.lean with OracleCallBound: NOT FOUND at this pin

Filename search over the clone at HEAD 4e305867 (`git ls-files`, pattern
BoundedOracle) returns no file, and `git log --all --grep=BoundedOracle`
returns no commit. A content grep (`rg -l` for OracleCallBound,
BoundedOracleProgram and BoundedOracleReduction over CslibFrontier and
CslibFrontierTests, plus a BoundedOracle filename grep over all clone Lean
files) completed in this room with no matches (empty output, exit 1). The
names OracleCallBound, BoundedOracleProgram and
BoundedOracleReduction, with fields qcount, qlen, totalQlen and alen, are
therefore not present in the clone at this pin by content as well as by
filename. Verdict for
item 1a: NOT VERIFIED at clone HEAD 4e305867. No structure fields are quoted
because none were opened. This is a pin-scoped budget fact (Fig 8 :40-42),
not a claim that no such module exists anywhere.

### Item 1b. cslib-frontier PR 2065 bounded-query oracle classes: OPENED (PR page and clone file)

PR page opened: https://github.com/cslib-community/cslib-frontier/pull/2065
(title verbatim: "feat(Classes/Oracle): bounded-query oracle classes and
P^{NP[O(log n)]} (#2062 M1)"). The PR body states the certificate shape:
"ComputableInPolyTimeWithOracleQueries A r f input output is the certificate
of ComputableInPolyTimeWithOracle, plus a request bound: against
languageOracle A the program makes at most r (input a).length requests,
counted by OracleComp.queriesWith." and "PNPLog enc := ... PWithOracleQueries
A (fun n => c * Nat.log 2 n + c) enc".

Clone file opened: CslibFrontier/Computability/Complexity/Classes/Oracle/BoundedQuery.lean.
Exact definition (lines 106 to 111):

```
def ComputableInPolyTimeWithOracleQueries (A : Set (List Bool)) (r : Nat -> Nat)
    (f : alpha -> beta) (input : alpha ... List Bool) (output : beta ... List Bool) : Prop :=
  Exists program : alpha -> WordQueryComp Unit beta,
    IsOraclePPTOn input output (fun a => OracleComp.interpret ProbOracleComp.query (program a)) /\
      forall a, OracleComp.interpret (m := Id) (languageOracle A) (program a) = f a /\
        (OracleComp.queriesWith (languageOracle A) (program a)).length <= r (input a).length
```

Exact iterate bound
(lines 86 to 89): "theorem OracleComp.length_queriesWith_iterate_le ... (h :
forall st, (queriesWith answer (step st)).length <= r) (n : Nat) (st :
State) : (queriesWith answer (iterate n step st)).length <= n * r". Exact
class definition (lines 196 to 197): "def PNPLog (enc : ...) : Set (Set ...)
:= Union over A in NP encBits, Union over c : Nat, PWithOracleQueries A
(fun n => c * Nat.log 2 n + c) enc".

Clone file opened: CslibFrontier/Languages/Probabilistic/Oracle/QueryCount.lean
lines 66 to 69: "abbrev IsQueryBounded (program : ProbOracleComp spec ...)
(n : Nat) : Prop := IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
program n", with doc "at most n external queries on every path, whatever its
private samples and the replies".

Local comparison (SlotIIAtom.lean lines 473 to 506, opened): "OCode mirrors
Mathlib's Nat.Partrec.Code constructors and adds one" (the query
constructor); "def OEvalnQ (O : Nat -> Bool) : Nat -> OCode -> Nat -> Option
(Nat x Nat)" returning output and the number of oracle queries made. So our
count is a pathwise natural number produced by the fuel-bounded evaluator
itself, where the cslib count is a list length (`queriesWith`) of a
terminating OracleComp program against a fixed language oracle, plus a
separate polynomial-time certificate. The iterate lemma is the same shape as
our prec-rounds accounting (per-round bound times rounds), but at the level
of terminating programs, not fuel-bounded codes.

### Item 2. TauCeti evaln with use (PR 44631): OPENED (PR page and Evaln.lean raw)

PR page opened: https://github.com/TauCetiProject/TauCeti/pull/44631
(title verbatim: "[Merged by Bors] - feat: compile oracle query substitution").
PR body quotes: "It proves exact partial evaluation, bounded inlining and
replay, and the least base-oracle use needed for replay of one or finitely
many runs."; "The least common use for a finite list of successful runs is
their maximum recorded base-oracle use."; "A concrete two-step search shows
that the maximum of the two simulation fuels can fail as an inlining bound."
The PR also states that pinned Mathlib's ordinary evaln "has no answer table
or recorded use", which matches our SlotIIAtom situation for plain
Nat.Partrec.Code.evaln.

Raw file opened: TauCeti/Computability/SingleOracle/Evaln.lean from main.
Exact Halt structure: "structure Halt where output : Nat; use : Nat" with
doc "its use, one more than the largest oracle address it queried, or 0 when
it made no query". Exact signature: "def evaln (sigma : Nat -> Option Nat) :
Nat -> Code -> Nat -> Option Halt", i.e. oracle answers first, then fuel k,
then code, then input. Module doc quote: "Hence a run at fuel k has input
below k and queries only addresses below k, so its use is at most k."

Exact monotonicity and use lemmas stated there (names and conclusions):
- `evaln_mono`: "A successful run persists, with the same output and use, at
  larger fuel" (forall k1 <= k2, evaln at k1 = some d implies evaln at k2 =
  some d).
- `evaln_unique`: two successful runs at any two fuels have the same output
  and use.
- `evaln_use_le`: "A successful run at fuel k has use at most k".
- `evaln_use_le_of_forall_eq_none`: if sigma supplies no answer at or above
  m, every successful run has use at most m.
- `evaln_eq_some_of_eqOn` (the use principle): a run against sigma succeeds
  with the same output and use against any answers agreeing with sigma
  below its use.
- `boundedAnswers` filters a run by "h.use <= u" before returning its output;
  `boundedAnswers_eq_some_of_le`: enlarging either bound retains any answer.

Mapping to tmCost/emptyQueries: our tmCost second component counts queries;
TauCeti use is a maximum address, not a count. The two measures are related
only by the trivial inequalities (count <= use when addresses are distinct
nonnegative integers and use is max-plus-one, but repeated queries to one
address break any equality). `evaln_use_le` (use <= fuel) is the direct
analogue of our banked query bound at fuel, and `evaln_mono` is the analogue
of our OEvalnQ persistence (`OEvalnQ_persist_le`, used in loop_collapse_30
D1). Neither gives a query-count bound below a gadget or altQ; both are
persistence and locality facts, already present in our evaluator in count
form. The one genuinely new ingredient shape is the use principle as an
oracle-agreement statement below a recorded bound: it is the ingredient a
visited-input charging argument would cite (a run depends only on answers
below its use), and loop_collapse_30 D3 already charges visited inputs
through stopIdx and Bsup in count form, without an agreement-below-use form.

### Item 3. Formalized-Agent-Foundations EvalnRegBound.lean: OPENED (raw text)

Raw file opened:
https://raw.githubusercontent.com/A-M-Berns/Formalized-Agent-Foundations/main/LogicalInduction/Framework/Machine/EvalnRegBound.lean
The file uses plain Mathlib `Nat.Partrec.Code.evaln` (no oracle constructor),
namespace `LogicalInduction.EvalnCompiler`, with `open Nat.Partrec (Code)`.

Exact rfind' register bound ingredient. Module doc quote: "`rfind'`'s body
forms `Nat.pair a m` with `m` advancing one per level, so `m` can reach
`m0 + fuel`". Exact definitions:
- "def rfWindowBound (s : Nat) : Nat := Nat.pair s (s + s)" with doc "the
  value `rfind'`'s body pairs up: `Nat.pair a m`, with `m` advancing one
  level per unit of fuel, so bounded by input plus fuel".
- codeRegBound rfind' clause: ".rfind' cf, s => codeRegBound cf (s +
  rfWindowBound s) + rfWindowBound s + 2".

Exact loop invariant statements:
- "def RfStateOK (st : Nat x Nat x Nat) (m : Nat) : Prop := st.1 + st.2.1 <= 1
  /\ st.2.2 <= m /\ (st.2.1 = 0 -> st.2.2 = 0)" (searching and found mutually
  exclusive; result never exceeds the current index).
- `rfIter_ok`: "forall (t : Nat) (st ...) (f m : Nat), RfStateOK st m ->
  RfStateOK (rfIter cf a st f m t) (m + t)".
- `rfLevel_ok`: one level preserves RfStateOK at m+1.
- `precRunG_val_le`: every level accumulator is bounded by "max
  (codeEvalBound cf s) (codeEvalBound cg s)" when "f0 + i <= s".
- `precLoopVals_ok` and `rfLoopVals_ok`: every level satisfies the compiled
  body's side conditions given a bound B dominating the window
  (`precWindowBound cf cg s + 2 <= B`, resp. `2 * rfWindowBound s + 3 <= B`).
- `codeRegBound_poly` and `codeMachineTime_poly`: the register bound and the
  step bound are polynomial for each fixed code.

Comparison with our banked telescope (loop_collapse_30 D1, opened): our
`stopIdx_le_of_eval` says a successful rfind' search outputting y from snd m
satisfies "stopIdx cf (pair a (m+k)) F <= y-(m+k)" for all k <= y-m, plus cf
success output 0 at (a,y) at remaining fuel F-(y-m). That is strictly more
information in the success direction (it ties the remaining distance to the
actual output y), where RfStateOK only records result <= current index
m+0+t as an unconditional register invariant. Conversely RfStateOK holds
also on failed and diverging searches (it is a state invariant, not a
success-conditioned statement), which our telescope does not claim. The
measures are orthogonal: theirs bounds compiled TM register values and Hoare
steps for plain evaln; ours bounds oracle query counts for the oracle
evaluator OEvalnQ. Portability: the code type matches (both are Mathlib
Partrec.Code constructors; ours adds the query constructor and returns a
count), but the bound statements do not transfer, because register width is
not query count and plain evaln has no queries to count. Nothing here is
stronger than loop_collapse_30 for SQ; the precRunG_val_le accumulator bound
is the same shape as our prec-rounds value bounds already banked in sqbound
(`prec_rounds_eval_straight` family), in register form.

### Item 4. Gasarch survey and Gasarch-Martin book: landing pages OPENED, PDFs EXISTS-NOT-OPENED

Book landing page opened: https://link.springer.com/book/10.1007/978-1-4612-0635-4
Exact bibliographic text on the page: "Bounded Queries in Recursion Theory",
Book, copyright 1999; authors William I. Gasarch and Georgia A. Martin;
series "Progress in Computer Science and Applied Logic (PCS, volume 16)";
publisher "Birkhauser Boston, MA"; hardcover ISBN 978-0-8176-3966-2
published 23 December 1998; softcover ISBN 978-1-4612-6848-2 published
13 July 2013; 353 pages. Table of contents on the page includes chapter
"Definitions and Questions" (pages 53 to 73) and "Q Versus QC" (pages 217 to
253). The page also states the framing: "We cannot use time or space, since
the functions are not even computable. Hence we need a new notion of
complexity ... that is quantitative".

Survey landing page opened: https://www.computer.org/csdl/proceedings-article/sct/1991/00160245/12OmNvlxJun
returned only the heading "CSDL | IEEE Computer Society" in this room; no
abstract text was returned, so no bibliographic detail beyond the URL path
(sct/1991) is claimed from that fetch.

PDF fetch attempted and failed: https://www.cs.umd.edu/~gasarch/papers/bdq-survey-tech.pdf
("Unable to fetch"). Verdict: the 1991 survey PDF and any book PDF are
EXISTS-NOT-OPENED in this room. The FQ(m,A) framework definition is
therefore NOT quoted from an opened source here. The user-supplied gloss
(FQ-style attainability: a function attainable with m adaptive queries and
no time bound, versus our fuel-bounded attainability) is recorded as a
gloss, not as a verified definition. Search-result snippets seen in this
room are not cited as opened pages, per protocol.

Mapping consequence: our attainability (OracleAttainsAt at a named clock
value, e.g. BothCollapseShadow line 1353 grep-level: altQ(d) attained at
clock 3d+4) is fuel-bounded and count-based; an FQ-style class would drop
the fuel bound and keep only the count bound. That is a strictly weaker
hypothesis shape (easier attainability, harder separation), so even if the
definition is confirmed later, it feeds the statement shape of SQ and PROD
(the targets are exactly "attainable with q queries at fuel F" versus
"empty-attainable with fewer"), not any proof step.

### Item 5. CLRS Chapter 17 potential method: landing OPENED, contents only

Page opened: https://walkccc.me/CLRS/Chap17/17.3/ (section 17.3, "The
potential method", exercise statements and solutions page). Exact amortized
equation on the page (17.3-4): "sum chat_i = sum c_i + Phi(D_n) - Phi(D_0)"
with amortized cost defined per operation as actual cost plus potential
change, and the telescope identity as the content of the method. No deep
reading of CLRS itself is claimed in this room; this is a landing and
contents check only, as instructed.

Correspondence to our potentials (one paragraph, no new claims): the CLRS
potential method charges each operation its actual cost plus the change of a
state function, and the total telescopes to actual cost plus endpoint
potential difference. Our PhiAssembly (ClockFreePhiShadow, grep-level:
`eval_empty_le_PhiAssembly`, `tmCost_empty_le_PhiAssembly`) and the EnvPrec
and Env5sharp majorants are exactly this shape with the state being the
remaining code and input: each constructor clause charges the sub-term
bounds plus a potential-like envelope term (the visited-input sum in the
rfind' clause), and soundness is the per-step inequality, with the telescope
appearing literally in loop_collapse_30 D1 (stopIdx decreases by at least
one per search step, so the sum of visited terms is bounded by the initial
distance y-m). CLRS adds no new ingredient; it names the charging discipline
our potentials already instantiate.

## VERDICT (per item)

- Item 1a (BoundedOracle.lean, OracleCallBound with qcount/qlen/totalQlen/
  alen fields, BoundedOracleProgram, BoundedOracleReduction): NOT VERIFIED
  at clone HEAD 4e305867. No file by that name, no fields quoted. Do not
  cite OracleCallBound as an existing upstream structure.
- Item 1b (PR 2065 bounded-query classes): VERIFIED OPENED. Real structures
  are ComputableInPolyTimeWithOracleQueries (existential certificate plus a
  queriesWith length bound), PWithOracleQueries, PNPLog, and the iterate
  lemma length_queriesWith_iterate_le. QueryCount.IsQueryBounded is the
  pathwise budget form. None of these is an OracleCallBound structure.
- Item 2 (TauCeti evaln with use): VERIFIED OPENED (PR page plus Evaln.lean
  raw). Signature evaln sigma k c n returning Option Halt with Halt.use =
  largest queried address plus one. evaln_mono, evaln_unique, evaln_use_le,
  evaln_use_le_of_forall_eq_none and the use principle evaln_eq_some_of_eqOn
  are stated there. Use is an address bound, not a query count.
- Item 3 (EvalnRegBound.lean): VERIFIED OPENED (raw text). rfWindowBound,
  RfStateOK, rfIter_ok (m+t), precRunG_val_le, precLoopVals_ok, rfLoopVals_ok
  are register and step invariants for plain Mathlib evaln compiled to a TM.
  Orthogonal to query counts; weaker than loop_collapse_30 D1 in the success
  direction, unconditional where ours is success-conditioned.
- Item 4 (Gasarch 1991 survey, Gasarch-Martin 1999 book): EXISTENCE VERIFIED
  by opened landing pages (Springer book page with full bibliographic
  record; IEEE CSDL page returned a heading only). Both PDFs are
  EXISTS-NOT-OPENED; the FQ(m,A) definition is NOT verified from an opened
  source in this room and is used only as a user-supplied gloss.
- Item 5 (CLRS Ch17 potential method): LANDING VERIFIED (17.3 page opened).
  The amortized-cost telescope equation is quoted from that landing page.
  Already instantiated by PhiAssembly and EnvPrec; no new claim.

## MAPPING TABLE (item to named open term)

| Item | Feeds SQ (emptyQueries below gadget at fuel k squared) | Feeds PROD (emptyQueries below altQ(d) at K=3d+4) | What it does not feed |
|---|---|---|---|
| 1a OracleCallBound | nothing: not verified at this pin | nothing: not verified at this pin | qcount/qlen/totalQlen/alen field names must not be cited as upstream |
| 1b BoundedQuery + QueryCount | statement-shape only: queriesWith length is a count like ours; length_queriesWith_iterate_le is the prec-rounds shape already banked in sqbound | statement target shape: a per-input count bound `<= r input.length` is the form Psi-v5/Env5sharp comparison would take if restated with r replaced by altQ(d) at fixed clock; IsQueryBounded pathwise form matches a forall-oracles count reading | no proof step for either target: their programs are terminating OracleComp with a poly-time certificate, ours are fuel-bounded OCode with no time certificate |
| 2 TauCeti use | nothing direct: use <= fuel is already our query bound shape; evaln_mono is our persistence | potential ingredient candidate only: the use principle (agreement below recorded use) is the visited-input charging shape loop_collapse_30 D3 uses via stopIdx and Bsup; a use-tagged tmCost variant would be a new evaluator, not a lemma about ours | query count: use counts addresses, not queries; repeated queries to one address separate the measures |
| 3 EvalnRegBound | nothing: register bound m0+fuel and RfStateOK (m+t) are value bounds for plain evaln; loop_collapse_30 D1 is stronger in the success direction (stopIdx <= y-(m+k)) | nothing direct: precRunG_val_le accumulator shape is already banked in prec-rounds form | oracle queries: plain evaln has none; portability fails at the measure, not at the code type (ours mirrors Partrec.Code plus query) |
| 4 Gasarch FQ gloss | statement shape only, unverified gloss: FQ-style attainability drops the fuel bound ours keeps | statement shape only, unverified gloss: oracle-attainable versus empty-attainable at a fixed count is the SQ/PROD attainability comparison | any proof step: definition not opened in this room |
| 5 CLRS potential | names the charging discipline of the sqbound prec and rfind' sums | names the charging discipline of PhiAssembly, EnvPrec and Env5sharp | no new lemma: correspondence only |

Exact remaining terms after this mapping (unchanged by this room):
- SQ: general frontier solving for arbitrary straight pairs in
  SquaredBoundShadow (sqbound_21 onward); no opened item above supplies a
  query-count bound at fuel k squared beyond what is banked.
- PROD: (i) budget-parameter Env5sharp2 with a BudOk trajectory predicate
  for arbitrary cf nesting (loop_collapse_30 remaining term i); (ii) an
  Env5sharp-base closed form replacing the Env5-tower Bsup (term ii);
  (iii) prec uniformity via EnvPrec2 with fuel-indexed budgets (term iii,
  blocked by Env5sharp fuel-nonmonotonicity). TauCeti use is a candidate
  ingredient shape for term (i) only if a use-tagged variant of tmCost is
  built in a sister room; it is not a drop-in lemma.

## BUILD AND COMMIT DISCIPLINE

No lean file is created in this room: no verified statement needed a new
conditional skeleton (the opened terms Halt.use, rfWindowBound, RfStateOK,
queriesWith and IsQueryBounded already exist upstream, and binding renamed
copies would be vacuous re-labelling), and items 1a and 4 could not be bound
at all because their texts were not opened. Sister-room lean and lake
processes were running during this room (checked by process list), so no
serialized build was started and no sister file was touched. This record is
the only output. No P=NP or P!=NP claim; external theorems conditional-cited
only through the quotes above.

CLASSIFICATION VERDICT scope: support item for SQ and PROD mapping only.
SQ verdict: UNKNOWN, frontier term unchanged. PROD verdict: UNKNOWN,
minimum stays 7 per loop_collapse_30. No target term closed, no target term
weakened, by this bibliography room.
