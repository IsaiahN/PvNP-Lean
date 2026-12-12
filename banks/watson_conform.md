# WATSON bank: the conform directory read (the Layer-4 instantiation's ground), 2026-12-12

Mode: **grounded** (the directory's own code settles instances; the record's figures settle the
reading). Read grade: repo fetch + file read, zero builds, zero compute. Scope: `conform/` on
branch `general-agent` only; repo-root files read only where a conform file quotes them. 31 files
+ README + ITEM fetched; arms.py read to l.680/4,476, stateful.py to l.985/2,255, wiring.json not
read (named in the closure below). Log: `conform_layer4_read_1327.log`.

No P=NP or P!=NP claim anywhere in this run. **P VS NP: OPEN.**

## QUESTION

What is the conform directory actually; which loop stages does it implement; is ruff the GROUND;
is the Tether kernel the FRAME submitting outputs for validation; does the Layer-4 pricing's
kernel-as-ground/keys-are-receipts shape hold; what would porting a second checker require.

## SEARCHED (first)

- Directory listing via GitHub API (`contents/conform?ref=general-agent`): 31 files. `ITEM` is
  16 bytes: `doc.consistency` -- the live declared item, matching `aim.py`'s ITEMS table entry
  ("mark a contradiction CONTESTED; repair only once Isaiah rules").
- `conform/README.md`: "The agent's own checks, not its behaviour. `arms.py` is the register of
  every switch (`TETHER_*`) ... `check.py` / `fast_check.py` are the commit gate ('the six' and
  the quick suite); `figtext.py` regenerates docs/01-FOUNDATIONS/03-FIGURES_TEXT.md from the
  SVGs ... the rest are the wiring, lint and identity checks the gate runs. **Nothing here runs
  during play.**"
- Repo root README: source map says "`conform/` the seats, figure census and focus check";
  architecture loop PERCEIVE -> ROUTE -> MINT -> ACCEPT -> SETTLE -> PROMOTE -> IMPORT -> REPEAT;
  four branches, "Swap the interface, keep the lineage".

## THE READ

### 1. What conform is, in its own vocabulary

**The check layer: 25 seats under one commit gate, plus one reference instantiation of the whole
loop graded by a linter it cannot touch.**

- `check.py` (the commit gate) holds the STAGES table: ruff, lint, kernel, stateful, shipped,
  census, recshape, evalctx, aim, landed, arms, layers, wiring, fixture, condition, demo, gate,
  panel, library, compile, figures, tests, m2, entry, percept = **25 seats**. It "SHELLS OUT to
  each component and **imports none of them**. A checker that imported the thing it checks would
  share its state, and the seam is the property that makes the others worth anything" (check.py
  header). Exit-code contract: 0 clean, 1 found something, 2 could-not-check-everything;
  DID-NOT-RUN is its own state, never folded into a pass.
- `fast_check.py` (the pre-commit gate): "A SEAT'S RESULT IS A FUNCTION OF ITS INPUTS"; a seat's
  fingerprint is the git blob ids of the files it reads IN THE INDEX; only an `ok` is ever
  reused; the working copy must match the index or the run REFUSES.
- `kernel.py` is one file, two halves, "separated by a seam that is load-bearing": ABOVE THE SEAM
  the Frame (a reference implementation of the full loop: perceive/route/mint/accept/settle/
  cite/choose/step, 12 cycles on a toy world); BELOW THE SEAM the Linter: "`Linter.run` takes a
  list of dicts. **It cannot reach into the object it grades**"; 14 witnessed checks (A2, A3, A4,
  A5, A6, A8, B1, B2, B3, B4, B5, B6, B15, A7); five states PASS/FAIL/VACUOUS/UNRUNNABLE/UNIMPL
  plus SUPPRESSED; "every check carries a witness, and so does its denominator".
- The seats are named for the defect that caused each (check.py inline): aim (work off the
  declared item), landed (trace says what the agent WANTED not what the press HIT), layers ("my
  leg isn't in one room and I in another"), wiring (built-but-never-wired), fixture ("wired
  together and not orphaned"), arms (525 switches, nobody computed the sum), evalctx, recshape,
  focus (the ground-focus line, deliberately NOT a blocking seat).

### 2. The loop-stage mapping (per stage, from the code's own terms)

| Tether stage | where conform holds it | file + citation |
|---|---|---|
| PERCEIVE | the bet-on-the-belief check: "A system that predicts from what it just saw has no model to be wrong"; B3 checks `from_value` = previous outcome | kernel.py Frame.perceive (history carries `(before, action, after)`); Linter B3 |
| ROUTE | the bins and their discriminator: TRANSFERRED / BROKEN_REBINDING / BROKEN_MECHANISM in the reference; "a bin without its discriminator is a label" enforced as A6; the refuse route at the layer boundary is `layers.py` (per LAYER, never per name) | kernel.py Frame.route; A6; layers.py crossings() |
| MINT | the bargain, checked not narrated: A2 enforces `term_bits + left_bits < base_bits`; the guards are a product (B4); pays is not closes (A3); reach claims must state their denominator (B1) | kernel.py Linter A2/A3/A4/B4/B1 |
| ACCEPT | the origin stamp: "stamped with where it came from and when" -- A8 refuses an accept without `origin`; `Library.add` writes `{"origin": origin, "cycle": cycle}` (where AND when) | kernel.py Frame.accept; A8 |
| SETTLE | the ground asked AND answered: B2 refuses a settlement row without `asked` and `ground_said`; the ground is an injected callable over held-out (value, action) pairs; "a ground that depends on the world around it is not a ground, it is another frame" | kernel.py Frame.settle + ground(); B2 |
| PROMOTE | the citation discipline: "until the ground settles it, a term is CANDIDATE: it may be held and it may not be cited" -- A5 keys on (slot, term); the capability's promote face is the manifests: wiring.py refuses a status transition without the manifest moving in the same commit | kernel.py Frame.cite + A5; wiring.py transitions(); fixture.py + fixture.json |
| IMPORT | the membrane as data: `scrub_check.py` refuses anything learned or minted while playing ARC from entering the general branch (no Kaggle material, no lineage/save/store data, no CLAUDE.md tracked); `door.py` (M7) refuses any module outside the door set touching knowledge files; layers.py is the same shape one level out | scrub_check.py HARD_PATHS; door.py DOOR table; layers.py |

So conform does not "implement" the loop as its subject; it **instantiates the loop once as a
graded reference (kernel.py's Frame) and then holds every stage's discipline as a check over the
record or the tree**. The root README's line "a record that a separate checker can fail" is
exactly this folder.

### 3. Is ruff the GROUND? (the corridor pricing's check)

**No -- refused by the code's own vocabulary, on its own rule.**

- ruff's role, as check.py states it: seat 1 of 25, "the layer boundary TID251 bans -- a domain
  fact imported by the loop". The boundary itself has since moved to `layers.py` ("per LAYER,
  never per name"), which records the reason: banning world.ACTIONS then gridworld.ACTIONS then
  arc_world's names "is the same defect three times"; "the REASONING side is enumerated ... and
  EVERYTHING ELSE IS ENVIRONMENT-SIDE BY DEFAULT". lint.py: "Four rules, and they are only the
  ones ruff cannot express. The layer boundary lives in pyproject as TID251 bans, because ruff
  does that natively and reimplementing it would be the reinvention no grep can see."
- The code enforces the exact rule the pricing needed: kernel.py's B2 cites Step 5 "'the ground
  settles it' / 'a gate passing is not the ground'" and refuses a settle row that does not carry
  what the ground was asked and what it answered. check.py's own seats are gates: a green report
  is not a verdict anywhere in this folder.
- What plays the GROUND in conform: (a) the **injected non-updating callable** -- `Frame(ground)`
  with "injected; the loop cannot modify it" and `ground()` paying over "held-out (value, action)
  pairs the term was never fitted to"; stateful.py builds the same from generated truth;
  (b) the **reviewer** -- aim.py's ITEMS are Isaiah's declared order ("ISAIAH, 2026-09-23: a
  direct order", "reviewer-signed"), focus.py's levels and stall are "the reviewer's axis",
  stamp.py exists because "a channel post's time is READ, never typed", arms.py defaults flip
  only "under Isaiah's settled/unsettled rule"; (c) the **world** through the two doors
  (`world` the Env contract, `interface` the action interface; layers.py: "THE TWO DOORS, and
  nothing else is one").

### 4. The Layer-4 pricing's verdict: **AMENDED, BANKED AS FOUND** (branch (b))

watson_tether_lean.md B4.1 prices: "the kernel as the ground (a lock whose keys are receipts,
Run 1243), the per-row certificate as the receipt, the byte gate as the provenance check, the
axiom audit as the acceptance layer's loss-mark reader."

Against the directory as read:

- **Holds exactly**: keys-are-receipts. The gate is a lock and every key is a receipt: the seat's
  exit code (three codes, not a filter -- "AN EXIT CODE IS A DECLARATION"), the ledger row
  (seq/cycle/step/slot/event/of/mode/detail, "a ledger field is a contract the loop honours"),
  the fingerprint ("if a seat passed before on a byte-identical fingerprint, that pass is reused
  and SAID SO, with the fingerprint and the commit it was earned on"), the panel stamp ("Each
  stamp binds its ledger to the tree that produced it: the sha256 of the ledger and of every
  project file the run imported"), wiring.json/fixture.json manifests.
- **Holds exactly**: byte gate as provenance check. fast_check.py refuses when "the working copy
  differs from the index on files seats read, so a reused pass would certify the index, not this
  tree"; panel.py stamps hash line-ending-normalised bytes and refuses STALE ledgers.
- **Holds exactly**: the loss-mark reader. The five-state report (PASS/FAIL/VACUOUS/UNRUNNABLE/
  UNIMPL + SUPPRESSED) is the acceptance layer reading its own loss: owed.py exists because "a
  green suite containing VACUOUS checks is not a lie, but it is not the claim a reader takes from
  it either"; lint.py prints "what it cannot see" (the BLIND table, ELSEWHERE / NO-BEHAVIOUR /
  NOT-EXPRESSIBLE / NOT-CHECKABLE).
- **Amended**: kernel-as-ground. In this codebase the kernel is the **graded frame**, the farthest
  thing from the ground: kernel.py's own seam docstring says the checker "NEVER TOUCHES THE
  FRAME"; the ground is what the frame cannot move ("injected; the loop cannot modify it"). The
  record-internal rule -- "a gate is not the ground; what settles is what pays" -- is not just a
  corridor line here, it is check B2 with a failure state. The amendment, in the code's own
  words: **the ground is an injected, non-updating, held-out payment function plus the reviewer;
  the kernel is the subject the seats refuse; the seats are the gate; the receipts are the keys.**
  The B4.1 mapping should re-key its "kernel as the ground" row to this before the corridor's
  Layer-4 theorem bank cites conform as the ground. Nothing else in the pricing moves; the LOW
  price stands (the content exists, only the mapping prices).

### 5. The seed's generality face: what porting a second checker requires

The interface's shape, stated as the data a port must supply:

1. **A row in the STAGES table** (check.py): (name, argv, what a non-zero exit means, the file it
   needs). That last field exists because "a missing SCRIPT starts Python fine and exits non-zero
   ... so it was reported as a stage that ran and found something -- with an asserted cause".
2. **The exit-code contract**: 0 clean, 1 found something, 2 could-not-check-everything; findings
   printed first, the tail last; the count of findings never truncated.
3. **An INPUTS fingerprint entry** (fast_check.py): the glob of files the seat reads, "data below,
   conservative: when unsure, more files"; plus run-file overlaps in RUN_WRITES/RUN_READS if it
   shares a ledger with another seat, and NEVER_CACHE if it reads working-tree state (aim does).
4. **A timeout row** (check.py STAGE_TIMEOUTS): "per-stage timeouts from measurement ... adding a
   row is recording a measurement, not widening a rule quietly" (lint: 1900s measured at 1261.6s;
   ~50% headroom).
5. **A witness inside the seat**: bad + ok fixtures with pinned counts (n_bad/n_ok/n_found),
   selftest on every invocation, SUPPRESSED when unwitnessed, "REINTRODUCE THE DEFECT, NEVER
   DISABLE THE CHECK", and "A GUARD WHOSE FAILURE PATH IS NEVER EXERCISED IS INDISTINGUISHABLE
   FROM ONE THAT CANNOT FAIL" (landed.py, layers.py, evalctx.py, recshape.py, figures.py, each).
6. **A record contract if it reads rows**: the ledger row shape; the three states and the scope
   line printed ("A ZERO FROM A NARROW REPORTER READS LIKE A ZERO FROM A WIDE ONE, SO THE SCOPE
   PRINTS" -- owed.py).

What ports cheaply: the rows-only seats ("domain-blind, reading rows only" -- check.py on gate;
kernel.py Linter "takes a list of dicts"), the AST-shape seats (any Python tree), the exit-code
and fingerprint machinery wholesale. What does not port without the two doors: the world-reading
seats (landed, panel, stateful, fixture) -- they bind a habitat through `world.bind`, so a new
world needs the Env contract and the action interface, per layers.py's bridge. The ruff row
specifically carries one native property: the TID251 banned-import table. A second linter ports
by replacing that one row and declaring what it checks natively; anything it cannot express
becomes its own witnessed seat, never an extension of a neighbouring rule (that is the recorded
failure: extending the banned-name list was "the same defect three times").

### 6. Face-by-face answers to the named questions

- **The Mint's bargain**: present and enforced, not narrated. A2: `term_bits + left_bits <
  base_bits` over mint rows, with the fixture carrying the failing arithmetic ("9.0+9.0 !< 1.0");
  the guards are a product (B4); the park verdict vocabulary distinguishes `depth_exhausted` from
  `unreachable` ("no frame certifies its own limit", B1).
- **The record**: the ledger row is the universal currency (seq, cycle, step, slot, event, of,
  mode, detail); three manifests move with the build (wiring.json, fixture.json, agent_atoms.json
  via libagree); the figure census is a check (figures.py: "every entry from F506 on carries a
  FIGURE CENSUS", and from F517 "a DERIVATION before the conclusion"; figtext.py matches quotes
  EXACTLY against the figure text: "the checker must be able to refuse").
- **The refuse route**: kernel.py route() emits the bin with its discriminator; the refusal face
  lives at the boundaries: layers.py (may not import a world), scrub_check.py (may not push
  learned data to the general branch), door.py (may not open a knowledge file outside the door
  set), evalctx/recshape (may not construct a Ctx or unpack a record off-contract). All four
  refusal checks carry planted-violation must-fail suites (door --must-fail, libagree
  --must-fail, the reintroduce-selftests).
- **The promote face**: the citation gate (A5, keyed (slot, term): "one settlement anywhere
  licenses nothing on another"), the transition manifests (wiring.py: "A capability changing
  between never-occurred and occurred is the event this check exists for"; fixture.py: the stage
  chain top-first, "a lower stage is not worth fixing while a higher one is dead"), and the
  gamma promotion-clause checks in stateful.py (test_the_promotion_clause_is_recorded).

### 7. The all-figures census (as far as this run's sources carry verbatim lines)

Quoted verbatim only where banked (watson_tether_lean.md quotes); every figure marked; no
invented quotes.

- Fig 1 :22/:28 (R per slot, never a global number; averaging loses live signals): **applied** --
  Linter A7 enforces exactly this ("R is measured per slot, never as a single global number",
  kernel.py A7 cite), contact.py and d5_press.py both state "per ledger, never pooled".
- Fig 2 :33 (the ground does not update): **applied** -- "injected; the loop cannot modify it",
  the ground's answer on the row (B2). No verbatim line in hand for :33 beyond the lean bank's
  sense; noted.
- Fig 4 :25-26/:30 (membrane: methods up, head starts down; dead reckoning): **applied** --
  scrub_check.py and door.py are the membrane as data; R_T-as-a-row named in lint.py's BLIND
  ("R_T as a row where the ruling says it is the admission criterion" -- the seventh lesson).
- Fig 5 :61-66 (preference held as a shape / commit the prediction): **applied** -- the
  pre-registration of this run; also arms.py holds every flip's before/after as ONE script with
  ONE flag, "0 is the one-flag control" throughout.
- Fig 6 :22/:30/:51-52 (import is the legal door; effects travel, causes do not; budget-limit
  imports): **applied** -- the two doors in layers.py; the scrub filter; "NOT unreachable" vs
  "unreached" split in B1 and owed.py.
- Fig 8 :34-37/:48 (Godel/Tarski/Chaitin; the farther field): **applied by record** -- the
  root README FAQ carries the same three; no conform file needs it; marked silent-in-conform.
- Fig 9 :44 (proofing absence): **applied** -- wiring.py's UNOBSERVABLE rule ("its zero could not
  have been anything else ... reported as a status" was the defect); owed.py's scope lines.
- Fig 10 :42-43/:45-46 (verifier non-access; authorable convention): **applied as discipline** --
  the seam ("it cannot reach into the object it grades"), the stamp/anchor conventions with their
  owner ("ISAIAH RULED THIS VALUE AND IT IS ISAIAH'S TO MOVE", check.py on the 180s constant).
- Fig 11 :70 (synthetic solve): **the sharpest applied figure** -- fixture.py prints its own
  limit in caps: "A FIXTURE PROVES WIRED. IT NEVER PROVES CAPABLE"; stateful.py: the harness's
  first half graded "the demonstration and not the product, which is A9 as a fact".
- Fig 12 (the bond; nothing re-earned): **applied** -- carry credit priced as log2(H+1) + left
  (arms.py TETHER_CARRY_PRICE, "Fig 12: nothing re-earned inside a run"); the figure-census
  chain (figures.py) is the bond as a check.
- Fig 13 :127-130 (the record IS the term; keep every cut ranked and reversible):
  **applied** -- the append-only ledger, the ranked cuts in stateful.py's
  test_the_residual_bound_loses_nothing ("cost + log2(V)*k >= base proves a term wrong on k of R
  cannot pay").
- Operators :78-81 (negation's open price; the OPEN ITEM): **applied as an arm** --
  TETHER_NOT_ATOM keeps "the alternative readable (F496)" because "the figures leave the price
  OPEN"; inversion named, nothing scored.
- Symbols (mode declaration): **applied** -- B15 "the mode must be stated", checked per row.

## VERDICT

1. **What conform is**: the agent's own check layer -- 25 witnessed seats under one commit gate
   (check.py/fast_check.py), a reference instantiation of the whole loop (kernel.py's Frame) with
   a linter across a load-bearing seam, the maintainer's seats (aim/focus/stamp), the membrane's
   seats (layers/door/scrub), the promote manifests (wiring/fixture), and the loss-mark readers
   (owed/lint --blind/figures). Nothing in it runs during play; all of it runs on the record.
2. **ruff is a seat, not the ground.** The ground in this code is an injected, non-updating,
   held-out payment function plus the reviewer; "a gate passing is not the ground" is enforced
   as check B2, not quoted.
3. **Layer-4 pricing: AMENDED, BANKED AS FOUND.** Keys-are-receipts, byte-gate-as-provenance,
   loss-mark-reader: hold exactly. Kernel-as-ground: inverted in this repository -- the kernel is
   the graded frame. Re-key the B4.1 row as in section 4; price unchanged (LOW, mapping only).
4. **The seed's generality face**: the portable kernel of the check layer is the rows-only seat +
   exit-code contract + fingerprint + witness discipline; the world-reading seats need the two
   doors (Env contract + interface). "Swap the interface, keep the lineage" holds at the seat
   level as: swap the STAGES row, keep the contract.
5. Cost if wrong: re-keying the Layer-4 ground row wrong would misprice the corridor's ground
   identity (a wrong atom above starting from primitives). Undoable: yes, one mapping row.
   Reversed by: a corridor file showing Lean's kernel genuinely occupying the ground role there
   (the corridor and the repo may price differently; they are separate instances, per-object,
   never averaged).

## THE ROWS

- **Landing row**: CONFORM READ | 31 files + README + ITEM | mode grounded | Layer-4 pricing
  AMENDED (keys-receipts/provenance/loss-reader hold; kernel-as-ground inverted) | port face
  priced (STAGES row + exit codes + fingerprint + witness + INPUTS; two doors for world seats) |
  ruff priced as seat 1 of 25, boundary role per LAYER since moved to layers.py | banked here +
  conform_out.json | refuters: any corridor file contradicting the re-keyed ground row; any
  conform file contradicting the loop-stage table above.
- **Next move (for the parent session, not this one)**: one mapping row in the Lean-corridor
  pricing -- replace "the kernel as the ground" with "the ground as an injected non-updating
  held-out payment function; the kernel is the graded frame; the seats are the gate; the receipts
  are the keys" -- and cite check.py's B2 line as the enforcement, not the corridor's say-so.
  Priced LOW; it is a re-keying of a banked row, not a new build.

## UNKNOWN AND THE CLOSURE SEARCHED

- Unread: arms.py l.681-4,476 (the seat logic below the 525-row table); stateful.py l.986-2,255;
  wiring.json (manifest data, shape known from its reader); ruff's own docs (its model cited only
  where the repo states it). Nothing in the read depends on these for the verdict; the port-face
  row cites the seat-logic pattern from five complete seats (landed/layers/evalctx/recshape/
  figures), not from arms' tail.
- Searched and absent: no file in conform claims ruff (or any single seat) settles the ground;
  the only "ground" vocabulary outside the loop is the injected callable, the reviewer, and the
  world. That absence is itself a banked result.
- Sources: https://github.com/IsaiahN/tether/tree/general-agent/conform (31 files, fetched raw);
  repo root README (four branches, architecture loop, source map); watson_tether_lean.md B4.1
  (the pricing under test); conform/ITEM ("doc.consistency").
