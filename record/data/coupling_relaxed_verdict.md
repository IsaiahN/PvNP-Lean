# THE COUPLING-RELAXED PREMISE QUESTION - the (12,10) wall's resolution shape

Session type: analysis (LEAN + the banked data; no enumeration; the resource
rule). Consumed: `record/data/lpq_nonvacuity.json` (the banked per-point
exhibits) + `LeanReceipts/Block2.lean` sections 10.0-10.3 (the premise
definitions, the extraction, the falsifier anatomy). Produced:
`record/data/coupling_relaxed_verdict.json` + `ScratchCouplingRelaxed.lean`
(the Lean pricing). **No P vs NP claim anywhere. FILTER language only.**

## 1. The wall's exact banked form

At (12,10) (nu* = 10.5; cap_scaled = 2; M = 21), the exact-cover charge
certificate (Lambda == 1 on support UNION {p}) is INFEASIBLE at exactly one
escape point, **p = 101100000100** (the same p on both dual vertices:
banked-dual and antimult-variant; 37/38 escape candidates SATISFIABLE
alongside - the exists-reading datum banked per-point at run 490/491):

- the support rows force the three pairing-triangle pair classes to total
  exactly 3/2: the half-weight points c = 101100001000,
  d = 101100100100, e = 101100000101 each covered by exactly two of the
  three classes at 1/2 each (the 3-cycle lambda_cd = lambda_ce =
  lambda_de = 1/2);
- every tight cube in each of those classes covers p
  (176/176, 48/48, 48/48 - `all_class_cubes_cover_p: true` on all three);
- so the p-row Lambda(p) is FORCED to 1/2 + 1/2 + 1/2 = 3/2, and the exact
  p-unit Lambda(p) = 1 is unreachable - the coupling form of the section-9
  flatness/parity wall, mechanism identified precisely.

Where the wall bites: NOT the consumption side. `certificate_mass_netQ`
(Block2 ~4410, kernel-checked) takes the p-unit as
`hpunit : 1 <= wLambdaQ lamQ p` - an INEQUALITY; the p-unit enters the
mass-net with a plus and a +1 bound, never an exactness requirement. The
wall bites ONLY in the extraction side: `farkas_exact_cover` (proven,
run 531) derives Lambda == 1 on support UNION {p} out of the Farkas
separation over the support-UNION-{p}-closed LP, and that exact p-unit is
what is infeasible. Notably the N-form certificate `lpChargeCert`
(Block2 ~3878) ALREADY carries `1 <= wPunit lam p` - the N-form was always
coupling-relaxed at p; the wall lived only in the Q-extraction.

## 2. The coupling-relaxed premise form, precisely

    chargeCertQ off wps cap p lamQ :=
      (forall pr in lamQ, 0 <= pr.2 /\ admissible pr.1 off = true /\
        (0 < pr.2 -> loadW pr.1 wps = cap))          -- tight-where-positive
    /\ (forall x in wps, wLambdaQ lamQ x.1 = 1)       -- exact cover on the support
    /\ (1 <= wLambdaQ lamQ p)                         -- the p-unit as an INEQUALITY

The relaxation is exactly the coupling hypothesis's weakening the data
suggests: the per-point unit rows on support UNION {p} are kept EXACT on
the support (where the mass identity needs them) and relaxed to a COVER
at the entering point p (where the consumption only needs >= 1). The mass
identity `cap * Sum(lambda) = M` is deliberately NOT a hypothesis: it is
derivable from tightness + the support clause by the interchange chain
`lpOpt_extract_chargeCertQ` itself runs, and it is banked-satisfied at
every exhibit anyway (cap*sum_lam = 21 = M).

The relationship to the banked premises is one-directional and strict:

- `lpQOptimal => exists lamQ, chargeCertQ` (the extraction delivers
  Lambda(p) = 1 >= 1) - packaged as `chargeCertQ_of_lpQOptimal`;
- the converse FAILS at the failing p (chargeCertQ holds there,
  lpQOptimal does not) - so the relaxed form is a genuine relaxation, not
  a restatement. The two quantifier shapes (forall-l signed optimality vs
  exists-lambda certificate) are independent proxies in the record's
  established sense, now with a third layer: chargeCertQ vs lpQOptimal.

## 3. THE VERDICT: (a) - the relaxed form CLOSES the wall

**The relaxed form's hypothesis HOLDS at the failing instance.** The
banked support-side certificate (12 tight classes, sum lambda = 21/2,
cap*Sum = 21 = M, exact cover on the support - `lpq_nonvacuity.json`
support_side, SATISFIABLE) over-satisfies the p-unit at the failing p:
the three pair classes carry lambda = 1/2 each and every one of their
cubes covers p, so Lambda(p) = 3/2 >= 1. **The coupling that broke the
exact form is exactly the over-satisfaction the inequality form
absorbs.** The certificate is p-independent - one family serves the
support side and every escape candidate:

| rung | exact form | relaxed form |
|---|---|---|
| (12,10) support side | SATISFIABLE | SATISFIABLE |
| (12,10) escape points | 37/38 | **38/38** |
| (12,10) failing p | INFEASIBLE (Lambda(p) forced 3/2 ≠ 1) | **SATISFIED (Lambda(p) = 3/2 ≥ 1)** |
| (10,12) | all (support + 39 escape points) | all |
| controls (14,31)/(14,32) | trivial (all-1 duals) | trivial |

Falsifier safety is AUTOMATIC for the relaxed form: the implication
`chargeCertQ => stallCond` is kernel-checked, so no instance can satisfy
the premise while stallCond fails. The three banked falsifier instances
(ce/fd/gw) fail the same relaxed p-unit form in N already
(`ceNoChargeCert`/`fdNoChargeCert`/`gwNoChargeCert` are kernel-checked
against `lpChargeCert`, whose p-clause is already the inequality form;
their refutations use only the support clause). The coexistence at the
failing p - a signed Q-assignment beating the mass M exists there (the
exact-cover infeasibility's separator branch, with Farkas now proven),
AND the relaxed certificate exists, AND stallCond is concluded - is
certified consistent by the proven implication: stallCond quantifies over
the demote/promote (N witness-vocabulary) adjustments, a different
quantifier from the signed-Q mass-beating assignments. The kernel
arbitrates: the beating Q-assignment cannot be realized as a
demote/promote witness, on pain of contradiction.

## 4. The Lean lemma shape (priced, not just named - it was small)

`ScratchCouplingRelaxed.lean` (compiled against the banked Block2): two
declarations, ~20 lines of proof, consuming ONLY banked kernel-checked
machinery:

- `stall_failure_explained_chargeCertQ (hcap) (hcert : chargeCertQ ...) :
    stallCond` - the body of `stall_failure_explained_lp_Q` with the
    Farkas extraction replaced by the hypothesis: obtain the three
    clauses, unfold stallCond, rintro the demote/promote witness, feed
    `certificate_mass_netQ`, omega. Consumed banked pieces:
    `certificate_mass_netQ` (proven), the `stallCond` predicate (the §2
    form), the falsifier-anatomy discipline (satisfied by the implication
    itself).
- `chargeCertQ_of_lpQOptimal` - the strict-weakening package off
    `lpOpt_extract_chargeCertQ`'s conclusion.

(Compile status: PASS - both declarations kernel-checked, scratch exit 0
with zero errors/warnings against the rebuilt banked Block2.)

## 5. What changes in the record's reading

The (12,10) boundary's "closed-but-vacuous extends through one point"
reading UPGRADES: under the coupling-relaxed premise the boundary point
is NON-VACUOUS - the premise is satisfiable there and the stall-condition
is concluded. The forall-escape reading (lpQOptimal) remains infeasible
at that p, so the honest two-layer statement is: **the signed-Q
LP-optimality premise FAILS at the failing p, while the demote/promote
stall-condition HOLDS there via the relaxed certificate.** The LP-duality
layer (farkas_exact_cover, run 531) stays banked as the extraction
machinery for the instances where the exact form closes; the relaxed form
is the certificate handed directly - the per-instance consumption form
the unbundle resolved (run 491), now with its own theorem.

Not claimed: no complexity claim of any kind; no claim that the relaxed
premise is "the LP's optimality" (it is not - it is a different, weaker
quantifier shape); the LP-duality equivalence at the failing p stands
untouched. **No P vs NP claim anywhere. Circle unchanged.**
