# WATSON-TETHER LOOP - CRYPTOMANIA'S ECHOES IN ECONOMICS AND INSTITUTIONS

PROVENANCE: a WATSON procedure run (figures first, world second) on one question, read-only.
No record edited, no commit, no build, no compute. The only artifact is this file.
SCOPE: this loop makes no P=NP or P!=NP claim and attempts no lower bound against any circuit
class. Every field reading below is a READING over a named source, never a verdict about the
mathematics.

---

## QUESTION

Cryptomania - the world where public-key cryptography exists - has a four-clause structure
(public/private asymmetry, indistinguishability, trapdoor, hardness). Economics and its
institutions are the most developed body of theory anywhere outside cryptography that reasons
about *private information and public action*. So the question is:

> Do economics and institutions echo cryptomania's structure, and does any echo CONSTRAIN it -
> predict something testable about it - or do they merely rhyme?

Each echo is marked REAL / DECORATIVE / SEPARATING. An echo corroborates a SHAPE; it never
proves EXISTENCE. The frame is Fig 8 :50-51, quoted verbatim below, read as: convergence on a
shape is corroboration at maximum independence, and only provenance separates derivation from
import. That is a statement about what an echo can *count as*, not a statement that an echo is
evidence of existence.

---

## STRUCTURE

Each clause checked against the definition given, then against what economics actually has.

| clause | definition | what would satisfy it | what economics shows | verified against |
|---|---|---|---|---|
| **S1 public/private asymmetry** | anyone can act; only the holder can undo | one side acts in public, the same side holds the only inverse | **SPLIT, not fused.** The uninformed party (principal, buyer, insurer) holds authority and designs the mechanism; the informed party (agent, seller, insured) holds the information. Who acts and who knows are *different* people. | Fig 10 :42-43; Akerlof; mechanism design |
| **S2 indistinguishability** | the hidden is not readable from the visible by any efficient instrument | no efficient procedure recovers the hidden from the public face | Present, but **Bayesian/observational, not computational**: the type is hidden because observing it is *costly*, not because it is *infeasible*. And equilibrium erodes it (signals, screening, reputation). | Fig 9 :19; Fig 14 :117-118; Akerlof, Spence, Rothschild-Stiglitz |
| **S3 trapdoor** | the inverse exists and is easy WITH the secret | a key turns hard inversion into cheap inversion | **Absent in the cryptanalytic sense.** Signaling has a *cheap public proof* (single-crossing: the high type finds the signal cheaper), not a trapdoor to a hard map. There is no hard forward direction to invert. | Fig 10 :84; Spence; mechanism design |
| **S4 hardness** | the asymmetry resists search - not mere ignorance | no efficient algorithm inverts even with the algorithm public | **Absent, and by construction.** Agents are unboundedly rational. The barrier is *incentive*, not computational: the agent could reveal but will not, unless the mechanism pays. Mechanism design is the theory of paying. | Fig 6 :21; Fig 8 :37; Fig 5 :42-43 |

The load-bearing clause is **S4**, exactly as in the general cryptomania loop. S1-S3 describe
*any* hidden representative with a public invariant. Only S4 makes the hiding computational
rather than definitional. Economics carries S1 (split), S2 (Bayesian) and a public-proof shadow
of S3, and it carries no S4 at all. It is the *mere-ignorance-plus-incentives* case that
cryptomania is defined to exclude - which is why it is interesting rather than empty: it is a
fully worked-out theory of the first three clauses without the fourth.

One structural point that the table hides: in cryptomania the holder of the secret is also the
one with the power to act (the decryptor, the signer), and the public side is a verifier who
cannot produce. In institutions the power to act (the principal's authority) and the secret (the
agent's type) sit on *opposite* sides. S1 as stated - "anyone can act, only the holder can undo"
- assumes they are the same side. Economics is the systematic study of what happens when they
are not.

---

## DOMAIN CENSUS

R (the object): the relation between a public face (price, contract, credential, action) and a
private face (type, effort, quality, information), together with the *institution* - the
arrangement that decides what crosses between them. R's arity is 2 for the bare relation and 3
once an institution is added (principal, agent, arrangement). Its symmetry is broken. Its scale
is the institution and the population it governs.

Fields, one line each (actors / currency / anchor), ordered by dependency:

| field | actors | currency | anchor |
|---|---|---|---|
| economics - market | seller, buyer | quality / price | price and profit |
| economics - signaling | signaler (informed), receiver | costly signal / belief | equilibrium wage schedule |
| economics - screening | insurer (uninformed), insured | contract menu / risk type | claims realized |
| economics - principal-agent | principal, agent | contract / effort | output and profit |
| economics - mechanism design | designer, agents | message, transfer / type | incentive compatibility + individual rationality |
| economics - theory of the firm | owner, manager, worker | authority / asset, effort | transaction cost, residual surplus |
| economics - commons | appropriator, monitor, rule-maker | rules-in-use / compliance | sustained resource |
| economics - credit / reputation | lender, borrower | credit history / repayment | default |

Partition: all eight were touched this pass. Primary text was read for Akerlof, Spence,
Williamson, Ostrom and (via the mechanism-design entry) the revelation principle and
Myerson-Satterthwaite. Rothschild-Stiglitz and Coase were read only at second hand (the
Wikipedia entries and Williamson's citation of Coase) because the originals are PDFs the fetch
tool rejects; they are marked `secondary only` wherever they appear.

Order by dependency: market (Akerlof) -> signaling and screening (Spence, Stiglitz) ->
principal-agent -> mechanism design -> firm (Coase, Williamson) -> commons (Ostrom) ->
credit / reputation. Each level consumes the level above: a signal is only meaningful inside a
market, a mechanism is a market with a designer, a firm is a mechanism with authority, a commons
is a mechanism without a central authority.

---

## TETHER (primary, verbatim)

Quoted from `watson/FIGURES_TEXT.md` before any conclusion. Grouped by what each line governs.

**What an echo can count as.**

- **Fig 8 :50** "But shared atoms are not the signature. Two frames can hold the same atom by
  convergence, reaching it separately, which is corroboration at maximum independence."
- **Fig 8 :51** "Convergent derivation and adopted import look identical in the contents. Only
  the record of where each came from separates them, and the surplus lives only where the
  closures differ."
  -> An economic echo found independently is corroboration at maximum independence - and still
  only corroboration of the *shape*. From the contents of the echo you cannot tell "economics
  derived the same structure" from "economics imported cryptography's vocabulary". Provenance
  separates them.
- **Fig 2 :40** "disqualifying for a verdict: agreement about the world is worthless when the
  agreeing frames share an evidence pool"
- **Fig 2 :41** "efficient for a convention: agreement about a shared meaning is the product,
  not a corruption of it"
  -> Economics and cryptography agreeing about what "private information" *means* is the
  convention case, which is fine. Their agreeing about whether hardness exists is the verdict
  case, and if both draw on the same CS literature, it is one pool.
- **Fig 14 :160** "the readings never settle each other: agreement between two projections is
  one evidence pool, not a witness. (Fig 2 :40-41.)"
- **Fig 7 :35** "A room's agreement is variation, not a verdict. Selection between rooms is
  where the ground votes."

**Whether economics can be an anchor for this question.**

- **Fig 2 :29-30** "An anchor is whatever settles the question and does not change its answer
  because of what any frame thinks. A measurement, an experiment, a counter, a market, a
  patient outcome. If it moves when you push on it, it is not an anchor."
  -> The figure itself names *a market* as an anchor. So economics is not automatically
  ineligible - it depends on the question.
- **Fig 2 :36** "An anchor is legitimate when the question is constitutively about it."
- **Fig 2 :37-38** "Human judgment is the right anchor for is this a good answer for a person,
  because the question is about people. It is only an instrument for is this code correct, and
  instruments can be wrong on axes they do not measure."
  -> For "do institutions allocate under private information", economics is an anchor. For
  "does computational hardness exist", economics is an instrument on an axis it does not
  measure. This is the governing line for the whole loop.
- **Fig 2 :45-46** "Frames range against the ground. They do not negotiate with it." / "The
  anchor is not a third party to the disagreement and it is not the tie-breaker in a vote."

**Institutions as conventions.**

- **Fig 10 :45-46** "It does author conventions, because nothing else can see across a seam." /
  "A convention makes no claim about the world; a verdict and an atom both do. The seat may
  author what has no truth value and nothing that does."
- **Fig 10 :47** "a convention that decides an outcome has stopped being one"
- **Fig 10 :49** "Declaring a meaning does not ground it."
- **Fig 10 :19** "-> install what can be violated"
  -> An institution is a convention, and its design problem is enforcement: install what can be
  violated. But a convention that starts allocating outcomes (a price, a property right) has
  become a mechanism, and needs a ground.
- **Fig 10 :82** "Three panels, one move: arrange for refusal. Nothing on the list is judgment,
  which is why the seat survives being held by someone who cannot see inside."
  -> Mechanism design is literally "arrange for refusal": design the game so that a self-
  interested agent's refusal is what produces the outcome. This is the strongest line-level
  match in the whole loop.

**The verifier and the witness.**

- **Fig 10 :42-44** "A verifier that can reconstruct the claim cannot verify it. Soundness
  requires the checker to be unable to produce what it is checking. Never a player, never a
  proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."
- **Fig 10 :84** "see also. Zero-knowledge proof systems, where the verifier's non-access to the
  witness is what makes the verification sound rather than a limitation it tolerates."
- **Fig 9 :16** "the edge can only be named from beyond it"
- **Fig 9 :19** "the witness is always imported"
- **Fig 9 :20** "-> "it is not in here" cannot be proved from inside"
- **Fig 9 :60** "Use filters for the budget and witnesses for the verdict. Never let a filter
  hand you a verdict."
  -> A signal, a price, a credit score is a *filter*: an instrument for the budget. A verdict
  needs the witness itself. Economics is a filter-maker; it does not deliver witnesses about
  hardness.

**The arrangement.**

- **Fig 12 :46-47** "A bond is the typed relation between two operands. There are seven, they
  are not interchangeable, and which one holds is not recoverable from the operands. A recipe
  that names only its ingredients has recorded half of itself."
- **Fig 12 :94** "The arrangement is the substance."
  -> The institutional analogue is exact in shape: a contract is not its parties, a firm is not
  its employees, a market is not its goods. The institution is the arrangement, and the
  arrangement is not recoverable from the ingredients.
- **Fig 12 :126-128** "A composition costs in two currencies, and they do not add. Bits price
  the description. Actions price finding out whether it holds. They are in different units, so
  a system holding one accounting cannot compare them and will not notice the shortfall."
  -> Economics has exactly this two-currency split (information cost vs effort/action cost), and
  exactly the same failure to add them.

**Closure and import.**

- **Fig 6 :21** "MINT composes inside the closure and can never add an atom."
- **Fig 6 :23** "No frame escapes its own closure. The bound moves only on contact with a frame
  whose closure differs."
- **Fig 6 :24** "Import from a live peer is debited against that frame's independence. A wrong
  atom costs more than starting from primitives."
- **Fig 6 :27** "Which is why some unreachability is depth and some is genuine absence, and from
  inside the frame the two look the same."
- **Fig 8 :39** "So a search that finds nothing is never a proof of absence."
- **Fig 8 :40-41** "Scope. These prove the metaframe is underivable. They do not prove any
  particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are
  different facts, and they issue different instructions."

**Habitat.**

- **Fig 11 :43** "The habitat is enumerated, never composed."
- **Fig 11 :49** "An actor's valence is relative to the residual, not a property it carries."
- **Fig 11 :61-62** "The seat's power is asymmetric. Introduction is available; exclusion is not.
  You can add an actor and you cannot subtract the habitat, because contact is a fact about the
  world and does not consult you."
  -> Institutional design has exactly this asymmetry: you can add a rule, a tax, a right; you
  cannot subtract the market it operates in.

**The mint bargain.**

- **Fig 5 :42-43** "The acceptance test is a bargain, not a threshold." / "A new term is worth
  having when stating it, plus what remains unexplained after it, costs less than what was
  unexplained before."
- **Fig 5 :50** "AMENDMENT - the gap has a fifth kind, and the pipeline has no branch for it."
- **Fig 5 :53** "refuted: a term we hold is wrong; a term is owed that says so"
- **Fig 5 :55** "What it removes is not a term but a term's standing to be composed over.
  Nothing leaves the library. What falls is the reach."

Tether verdict per domain, kept separate:
- Economics as an *anchor* for allocation questions: **Fig 2 :29 with :36** - legitimate when the
  question is constitutively about markets.
- Economics as an *instrument* for hardness: **Fig 2 :37-38** - single-source, and it says an
  instrument can be wrong on axes it does not measure. This governs the whole loop.
- Institutions as conventions: **triangulated** - Fig 2 :41 and Fig 10 :46-47 agree with low
  overlap (one is about agreement's valence, the other about the seat's authoring limits).
- Mechanism design as "arrange for refusal": **single-source** - Fig 10 :82, no second line.
- The theory of the firm / commons: **silent** - no figure line governs them directly; Fig 11
  :43, :61-62 touch them at the habitat level only.
- The overall question "does an economic echo constrain cryptomania": **gap** - no figure line
  governs it. Fig 8 :50-51 governs what an echo counts as; Fig 2 :37 governs whether the
  instrument is on the right axis. Neither decides the constraint question.

---

## WORLD (secondary - the echoes table)

Every source below was opened this pass unless marked. Quotes carry author/venue/year where the
source carries them. Where the original is a PDF the fetch tool rejects, that is said plainly
and the text quoted is from the search-returned scan text.

### The table (condensed)

| field | reading | source | what is HIDDEN | proved or assumed | separator | class |
|---|---|---|---|---|---|---|
| market for lemons | quality known to seller, not buyer; average price drives out good cars | Akerlof 1970, QJE 84(3):488-500 | the quality of each car | adverse-selection equilibrium is a model theorem; the asymmetry is **assumed** | no hardness: ownership, repetition, warranty, licensing learn the quality | **DECORATIVE** (S1 loose, S2 yes, S3 no, S4 no) |
| signaling | the informed party reveals type by buying a costly signal | Spence 1973, QJE 87(3):355-374 | the worker's ability | separating equilibrium is a fixed point of beliefs; **continuum of equilibria** | the signal is a *public proof*, not a trapdoor; cost differential, not a secret key | **SEPARATING** on S3/S4 |
| screening | the uninformed party designs a menu; types self-select | Rothschild-Stiglitz 1976 (`secondary only`) | the insured's risk type | no pooling equilibrium; separating equilibrium under conditions | the uninformed side holds the design power; no hardness | **DECORATIVE** |
| principal-agent | hidden action after contracting | Wikipedia `Principal-agent problem`; Holmstrom 1979 | the agent's effort | incentive contracts are theorems; the hidden action is assumed | monitor / piece rate / tournament: the principal buys observability | **DECORATIVE** |
| mechanism design | the designer elicits private types through an incentive-compatible game | Hurwicz, Maskin, Myerson (Nobel 2007); Wikipedia `Mechanism design` | the agents' types | revelation principle: truthful direct mechanism suffices; Myerson-Satterthwaite: efficient trade impossible | the type is **elicitable at a price** - the exact opposite of S2+S4 | **SEPARATING** |
| theory of the firm | authority and governance substitute for market contracting under opportunism | Coase 1937 (`secondary only`); Williamson 1979, JLE 22(2):233-261 | effort, asset value, future contingencies | economizing on transaction costs is a hypothesis; opportunism assumed | no trapdoor, no hardness; governance is a cost comparison | **DECORATIVE** |
| commons | local appropriators monitor and sanction to sustain a shared resource | Ostrom 1990, *Governing the Commons* | each appropriator's actual withdrawal | design principles are empirical generalizations, not theorems | the hidden becomes **cheaply observable to peers** - an efficient instrument exists | **DECORATIVE**, **SEPARATING** on S2 |
| credit / reputation | a public history stands in for a private type; repetition disciplines | adverse-selection entry; Ostrom's monitoring | the borrower's future behaviour | reputation equilibria are model results | the history is a public inverse; repetition is anti-hardness | **DECORATIVE** |

### Per-field, with what was read

**Market for lemons (Akerlof 1970).**
Source read: the JSTOR scan text of Akerlof, "The Market for 'Lemons': Quality Uncertainty and
the Market Mechanism", *Quarterly Journal of Economics* 84(3):488-500, 1970, as returned by
search (the sfu.ca and Illinois copies). The original PDF could not be fetched (the fetch tool
rejects `application/pdf`). Verbatim: "An asymmetry in available information has developed: for
the sellers now have more knowledge about the quality of a car than the buyers." And: "For most
cars traded will be the 'lemons,' and good cars may not be traded at all." And: "The purchaser's
problem, of course, is to identify quality. The presence of people in the market who are willing
to offer inferior goods tends to drive the market out of existence." And the sentence that
matters most for this loop: "Numerous institutions arise to counteract the effects of quality
uncertainty." - with warranties and licensing "not only indicate quality but also give the
consumer a means of retaliation if the quality does not meet expectations."
- Hidden: the quality of the individual good.
- Proved or assumed: the unraveling equilibrium is a theorem *inside the model*; the information
  asymmetry is an assumption.
- Separator: **no hardness.** The quality is learnable - by owning, by warranty, by brand, by
  licence, by repetition. Every one of those is an efficient instrument, and the paper's own
  point is that institutions are exactly the instruments that appear.
- Class: **DECORATIVE.** S1 is loose (the buyer can act, and the seller - the holder - is the
  one who can reveal, so the sides are split); S2 holds before institutions; S3 fails; S4 fails.

**Signaling (Spence 1973).**
Source read: the paper text as returned by search, plus *Signalling (economics)*, Wikipedia.
Verbatim (paper): "An equilibrium is best thought of as a set of beliefs that are confirmed or
at least not contradicted by the new data at the end of the loop just described." And: "The
equilibria are not equivalent from the point of view of welfare." Verbatim (Wikipedia summary
of Spence): "Signals are most informative when they are differentially costly, meaning they are
highly costly for low-quality signalers and less costly for high-quality signalers." And the
single-crossing condition from `Mechanism design`: "the Spence-Mirrlees condition ... the
agent's MRS is increasing in type."
- Hidden: the worker's ability.
- Proved or assumed: the separating equilibrium is a fixed point of beliefs; there is a
  continuum of equilibria, and welfare differs across them - so the *content* is not pinned.
- Separator: **the signal is a public proof, not a trapdoor.** The high type finds the signal
  cheaper; that is a cost differential, publicly known, not a secret key. And there is no hard
  forward map to invert: the receiver does not invert anything, it updates.
- Class: **SEPARATING.** It carries S1 and S2 and a *shadow* of S3 (the holder's inverse is
  cheap), and it shows that the shadow can be produced by a public cost asymmetry with no
  secrecy at all. That is a real separation: S3 does not imply a secret key.

**Screening (Rothschild-Stiglitz 1976) - `secondary only`.**
Source read: *Adverse selection*, Wikipedia. The primary paper was not opened (PDF). Verbatim:
"Most of the current market analysis on competitive equilibrium market with adverse selection is
based on the research results of Rothschild and Stiglitz (1976)." And on the structure: "Unlike
quality signalling where the better informed party acts first, screening is better suited when
the uninformed party needs to make the initial decision in participating in a contract."
- Hidden: the insured's risk type.
- Proved or assumed: no-pooling / separating equilibrium results are theorems in the model.
- Separator: **the uninformed side holds the design power.** This inverts cryptomania's S1: in
  crypto the secret-holder is the actor; here the non-holder is the designer and the holder is
  the respondent.
- Class: **DECORATIVE** (and `secondary only`).

**Principal-agent / moral hazard.**
Source read: *Principal-agent problem*, Wikipedia; *Adverse selection*, Wikipedia (the
adverse-selection / moral-hazard distinction, which it attributes to Hart and Holmstrom 1987).
Verbatim: "Principal-agent models typically either examine moral hazard (hidden actions) or
adverse selection (hidden information)." And: "the principal cannot directly ensure that the
agent is always acting in the principal's best interest ... where elements of what the agent
does are costly for the principal to observe."
- Hidden: effort (after the contract) or type (before it).
- Proved or assumed: the optimal contract results are theorems; the hiddenness is assumed.
- Separator: **no hardness.** The principal's response is to *buy observability* - monitor,
  piece rate, tournament, bond. The barrier is a cost, and costs are paid.
- Class: **DECORATIVE.**

**Mechanism design (Hurwicz, Maskin, Myerson).**
Source read: *Mechanism design*, Wikipedia. Verbatim (Hurwicz, quoted there): "in a design
problem, the goal function is the main given, while the mechanism is the unknown. Therefore,
the design problem is the inverse of traditional economic theory, which is typically devoted to
the analysis of the performance of a given mechanism." Verbatim (revelation principle): "To
every Bayesian Nash equilibrium there corresponds a Bayesian game with the same equilibrium
outcome but in which players truthfully report type." Verbatim (Myerson-Satterthwaite):
"Myerson and Satterthwaite (1983) show there is no efficient way for two parties to trade a good
when they each have secret and probabilistically varying valuations for it, without the risk of
forcing one party to trade at a loss."
- Hidden: the agents' types.
- Proved or assumed: the revelation principle is a theorem; Myerson-Satterthwaite is an
  impossibility theorem; incentive compatibility is a constraint, not an assumption about
  computational limits.
- Separator: **the type is elicitable at a price.** This is the crucial separation. In
  cryptomania, S2 says the hidden is not readable by *any efficient instrument*, and S4 says
  this survives full knowledge of the algorithm. In mechanism design, the hidden *is* readable
  by an efficient instrument - a truthful direct mechanism with the right transfers - and the
  only obstacle is that the agent must be paid. That is a barrier of incentives, not of
  computation, and it is a barrier the theory systematically erodes.
- Class: **SEPARATING.** It is the one field that most nearly predicts the shape and then
  predicts its *dissolution* rather than its hardness.

**Theory of the firm (Coase 1937 `secondary only`; Williamson 1979).**
Source read: Williamson, "Transaction-Cost Economics: The Governance of Contractual Relations",
*Journal of Law and Economics* 22(2):233-261, 1979, as returned by search; and *The Nature of
the Firm*, Wikipedia, for Coase. Verbatim (Williamson): "opportunism is a central concept in
the study of transaction costs"; "Opportunism is a variety of self-interest seeking but extends
simple self-interest seeking to include self-interest seeking with guile"; "the joining of
opportunism with transaction-specific investments ... is a leading factor in explaining
decisions to vertically integrate"; and the three dimensions: "uncertainty, frequency of
exchange, and the degree to which investments are transaction-specific as the principal
dimensions for describing transactions." Verbatim (Coase, via Wikipedia): the firm emerges
because it avoids "search and information costs, bargaining costs, keeping trade secrets, and
policing and enforcement costs" of using the market.
- Hidden: effort, asset value, future contingencies.
- Proved or assumed: transaction-cost economizing is a hypothesis with evidence; opportunism is
  assumed.
- Separator: **no trapdoor and no hardness.** Governance is chosen by comparing costs, and the
  costs are observable in principle.
- Class: **DECORATIVE.**

**Commons (Ostrom 1990).**
Source read: the book text as returned by search (*Governing the Commons*, Cambridge UP, 1990).
Verbatim: "Private benefits are allocated to those who monitor." And: "Graduated punishments
ranging from insignificant fines all the way to banishment, applied in settings in which the
sanctioners know a great deal about the personal circumstances of the other appropriators and
the potential harm that could be created by excessive sanctions, may be far more effective than
a major fine imposed on a first offender." And: "quasi-voluntary compliance is contingent on
the compliance rate of others." And: "If information is not freely available about compliance
rates, then an individual who monitors obtains valuable information from monitoring." And:
"monitoring and sanctioning are undertaken not by external authorities but by the participants
themselves."
- Hidden: each appropriator's actual withdrawal.
- Proved or assumed: the design principles are empirical generalizations from cases, not
  theorems.
- Separator: **the hidden becomes cheaply observable to peers.** Local monitoring is an
  efficient instrument - it exists, it is used, and the institution is built to make it cheap.
  That directly contradicts S2 in the strong form, and it is exactly the opposite of a
  computational barrier.
- Class: **DECORATIVE**, with a **SEPARATING** note on S2.

**Credit / reputation (census-level, folded from the above).**
No separate source opened. Read from the adverse-selection entry (banking section) and Ostrom's
monitoring. A credit history is a public inverse: the private type (will repay) is compressed
into a public record that any lender can read. Repetition makes the type eventually learnable.
- Class: **DECORATIVE**, same reason: an efficient public instrument for the hidden exists.

---

## TRIANGULATE

Per field: the figures' verdict, then the world, then corroborates / silent / conflicts.

| field | figures' verdict | world | status |
|---|---|---|---|
| market for lemons | silent on economics; Fig 2 :29 names a market as anchor | asymmetry + unraveling read | **silent** on hardness; the shape is corroborated and S4 is absent |
| signaling | Fig 10 :82 "arrange for refusal" (single-source) | cost-differential equilibrium read | **corroborates** the "arrange" reading; **conflicts** with S3-as-secret |
| screening | silent | `secondary only` | **silent** |
| principal-agent | Fig 9 :60 filters vs witnesses (single-source) | incentive contracts read | **corroborates** that a filter is not a verdict |
| mechanism design | Fig 10 :82; Fig 10 :47 | revelation principle, Myerson-Satterthwaite read | **corroborates** the arrangement reading; **separates** on S2/S4 |
| theory of the firm | Fig 11 :43, :61-62 (habitat-level only) | Williamson read | **silent** |
| commons | Fig 10 :19 "install what can be violated" | Ostrom read | **corroborates** the enforcement reading; **separates** on S2 |
| credit / reputation | silent | census only | **silent** |

Triangulation rule stated plainly: two figures agreeing is one evidence pool. Economics and the
figures agree on the *arrangement* reading (the institution is the arrangement, Fig 12 :94;
enforcement is the design problem, Fig 10 :19), and that agreement is between two pools that
are genuinely different - a 1990 political economy of commons and a formula about the seat that
authors conventions. That is the strongest independent corroboration in this loop. It is still
corroboration of the *shape*: neither says anything about computational hardness.

### RECURSE (the Fig 9 narrowing)

Fig 9 splits the question into three ranges: **verdict** (is φ* in here at all), **lookup**
(which frame holds it), **narrowing** (which one is it). Applying it:

1. **Verdict - is a constraining economic echo in here at all?** Fig 9 :20: "it is not in here"
   cannot be proved from inside. Fig 8 :39: a search that finds nothing is never a proof of
   absence. So the verdict this pass can issue is only: *no constraining echo was found*, not
   *there is none*. The one thing found is a refusal, not a hardness.
2. **Lookup - which frame holds it?** The frame whose closure predicts S4 is complexity theory,
   not economics. Economics' closure predicts S1, S2 and the *incentive* resolution of S2. Per
   Fig 9 :19 the witness is always imported: economics cannot witness hardness for itself, it
   would have to import the atom from CS.
3. **Narrowing - which one is it?** Among the economic subfields, mechanism design is the one
   whose closure predicts the shape most precisely ("arrange for refusal", Fig 10 :82). And
   what it predicts is the *refusal* of S4: a type is elicit-able by an incentive-compatible
   mechanism. That is a term of the fifth kind (Fig 5 :50-53): a residual whose content is that
   a held regularity - "private information implies a hard barrier" - is false, and the term
   owed says so.

So the recursion terminates not at a hardness atom but at a **refusal atom**: economics mints
`not-(S1+S2 => cryptomania)`. Per Fig 5 :55, "What it removes is not a term but a term's
standing to be composed over. Nothing leaves the library. What falls is the reach." The reach
that falls is the reach of the inference from shape to existence - not the reach of
cryptomania itself.

---

## VERDICT

**Which echoes are real.**
- **REAL** (S1+S2 carried, arrangement carried): the market-for-lemons asymmetry and its
  institutional responses; Ostrom's monitoring-and-sanctions architecture; Williamson's
  governance. These reproduce the *form* - a public face, a private face, an institution that
  decides what crosses - with no hardness.
- **SEPARATING** on S3/S4: mechanism design. It is the one field that states the shape exactly
  and then proves the shape is *resolvable by incentives*: revelation principle (the type can be
  elicited truthfully), Myerson-Satterthwaite (efficient trade is nonetheless impossible - an
  impossibility about *surplus*, not about *hiding*). Signaling separates differently: a public
  cost differential produces the holder's cheap inverse without any secret key.
- **SEPARATING** on S2: the commons. Peer monitoring makes the hidden cheaply observable; the
  institution is built to make it cheaper, not harder.
- **DECORATIVE**: lemons, screening, principal-agent, firm, credit/reputation. Each has S1/S2,
  each fails S3 and S4.

**Whether any echo CONSTRAINS cryptomania rather than rhymes.**
The honest answer is a split one.

1. *None constrains cryptomania's existence.* Economics' theorems hold whether or not one-way
   functions exist; no economic impossibility theorem forbids a hard problem, and none requires
   one. Economics is **indifferent** to cryptomania, and indifference is not evidence in either
   direction (Fig 8 :39). A stronger claim - "institutions prove cryptomania is unnecessary" -
   would be a proof of absence from a failed search, which the figures forbid.

2. *One constrains the INFERENCE from shape to existence*, and that is the real finding. The
   economic echoes show S1+S2+S3-shadow recurring in systems with provably no computational
   hardness, where the hidden is resolved by prices, signals, monitoring and sanctions. So
   "this shape appears everywhere" carries no evidential weight for S4. The shape is
   corroborated at maximum independence (Fig 8 :50) and the corroboration is exactly what the
   separation predicts it would be under both hypotheses - so it does not discriminate. That
   refusal is a genuine constraint on the abductive argument, not on cryptomania.

3. *One constrains the direction of the analogy.* Mechanism design is the theory of a designer
   who knows the algorithm and cannot see the type - and it says the designer's best move is to
   make truth-telling optimal. Cryptomania says the opposite: the adversary knows the algorithm
   and truth-telling is not merely non-optimal, it is not achievable by any efficient
   instrument. If institutions are the echo, they echo the *verifier* side, and they echo it as
   a system that *pays the prover*, where cryptography is a system that *cannot* pay the prover
   into truth. That is a structural mismatch, and it is the sharpest thing this loop found.

**The honest bottom line.**
- An echo CAN establish: that the public/private arrangement is not parochial to cryptography -
  it is the central object of institutional economics, worked out in far more institutional
  detail than cryptography has ever needed. It recurs, and it recurs most completely where
  there is no hardness at all.
- An echo CANNOT establish: anything about S4. Economics has no hardness assumption, no
  hardness theorem, and no lower bound; it assumes unbounded rationality and studies incentives.
  It supplies the shape and removes the one clause that makes the shape cryptomania.
- The ladder rung reached: the arrangement is corroborated across two genuinely independent
  pools (Fig 12 :94 / Fig 10 :19 against Ostrom and Williamson); the trapdoor is corroborated
  only as a *public proof shadow* (Spence), never as a secret key; the hardness is corroborated
  nowhere. The echo hunt raises the arrangement's standing and leaves cryptomania's existence
  exactly where it was - open, and decided by an instrument, not by an analogue.

What would reverse this: a non-cryptographic institution in which the hidden is provably *not*
resolvable by any incentive-compatible mechanism (a strengthening of Myerson-Satterthwaite from
"cannot trade efficiently" to "cannot elicit the type at any price") *and* which nevertheless
sustains the institution - that would be a true hardness echo. Or, in the other direction, a
proof that no economic mechanism can elicit a type whenever a one-way function exists - that
would make economics *depend* on cryptomania and turn indifference into constraint. Neither was
found this pass. What would not reverse it: more fields showing S1/S2 alone, because that is the
same evidence pool in more spellings (Fig 8 :50).

---

## SOURCES

All opened this pass unless marked. Never cited unread.

1. Tether figures: `watson/FIGURES_TEXT.md` (canonical text extract of the SVGs). Lines cited:
   Fig 2 :29-31, :36-38, :40-41, :45-46; Fig 5 :42-43, :50, :53, :55;
   Fig 6 :21, :23-24, :27; Fig 7 :35; Fig 8 :37, :39-41, :50-51; Fig 9 :16, :19-20, :60;
   Fig 10 :19, :42-44, :45-49, :82, :84; Fig 11 :43, :49, :61-62;
   Fig 12 :46-47, :94, :126-128; Fig 14 :117-118, :160.
2. Akerlof, "The Market for 'Lemons': Quality Uncertainty and the Market Mechanism",
   *Quarterly Journal of Economics* 84(3):488-500, 1970 - https://www.sfu.ca/~allen/Ackerlof.pdf
   (JSTOR scan text read via search; the PDF itself is not fetchable by this tool).
3. Spence, "Job Market Signaling", *Quarterly Journal of Economics* 87(3):355-374, 1973 -
   https://www.sfu.ca/~allen/Spence.pdf (paper text read via search).
4. *Signalling (economics)*, Wikipedia - https://en.wikipedia.org/wiki/Signalling_(economics)
5. *Adverse selection*, Wikipedia - https://en.wikipedia.org/wiki/Adverse_selection
   (carries Rothschild & Stiglitz 1976, *QJE*; Hart & Holmstrom 1987; Myerson-Satterthwaite).
6. *Mechanism design*, Wikipedia - https://en.wikipedia.org/wiki/Mechanism_design
   (carries Hurwicz; the revelation principle; Myerson-Satterthwaite 1983; the Spence-Mirrlees
   single-crossing condition; Nobel 2007).
7. *Principal-agent problem*, Wikipedia -
   https://en.wikipedia.org/wiki/Principal%E2%80%93agent_problem
8. Williamson, "Transaction-Cost Economics: The Governance of Contractual Relations",
   *Journal of Law and Economics* 22(2):233-261, 1979 -
   https://josephmahoney.web.illinois.edu/BA549_Fall%202010/Session%203/Williamson%20(1979).pdf
   (paper text read via search).
9. Coase, "The Nature of the Firm", *Economica* 4(16):386-405, 1937 - read via
   *The Nature of the Firm*, Wikipedia - https://en.wikipedia.org/wiki/The_Nature_of_the_Firm
   (the primary text was not opened).
10. Ostrom, *Governing the Commons: The Evolution of Institutions for Collective Action*,
    Cambridge University Press, 1990 - https://www.actu-environnement.com/media/pdf/ostrom_1990.pdf
    (book text read via search).

Consulted only as search snippets, NOT cited as read: Rothschild & Stiglitz 1976 (primary),
Coase 1937 (primary), the NBER and MIT lecture PDFs on adverse selection.
