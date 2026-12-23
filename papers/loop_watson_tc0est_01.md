# Loop watson_tc0est_01: WATSON search for literature inhabiting SepTC0Hyp.accurate (general TC0 estimator field)

Scope: records-only literature search. No P=NP claim, no P!=NP claim,
no TC0 claim. HEAD at start: `65b181ae` (dial_43). Dirty sister files
in the tree at start (`lean/FrontierB3bMint.lean`,
`lean/SettlementDialShadow.lean` insertions, untracked olean/buildlog)
are not this room's work and are not committed here.

DECIDES: whether any opened 2019-2026 source inhabits the general
`SepTC0Hyp.accurate` field (deterministic estimator, every depth `d`,
every size exponent `c`, circuits of size at most `(inputLen C)^c`,
error tending to 0, runtime in `Tc0RuntimeShape`), or approaches it
under a named restriction.
HOURS: census re-read of the target bundle (below), web searches on
PRGs for TC0/threshold circuits, polytopes and thresholds of
halfspaces, deterministic approximate counting for PTF/threshold
circuits, k-wise/small-bias structured spaces, Sylvester-Gallai
arithmetic pseudorandomness; primary-source fetches listed in
Receipts.
PRIOR CASE: dial_01 (SepTC0Hyp bundle), dial_09 (HHTT wire-bounded
survivor banked), dial_11 (randomized Monte Carlo trivial, white-box
uniform construction is the field). Per-candidate verdicts below are
never averaged.
ANALOGUE: dial_09 dispositions (wire-bounded survivor, GC0 strictly
weaker class).
LIMIT: opened sources only; search-result snippets are labelled
SEARCH-TEXT and never cited as opened papers. Fetch failures are
recorded verbatim in Receipts.

## 1. TARGET FIELD (verbatim quote)

From `lean/FrontierTC0Shadow.lean:37-60` (`Tc0RuntimeShape` and
`Tc0EstimatorHyp`, replayed verbatim in `SettlementDialShadow.lean`
lines 61-77):

```lean
def Tc0RuntimeShape (t : Nat -> Nat) : Prop :=
  ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ M : Nat, ∀ n,
      (t n : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

structure Tc0EstimatorHyp (Circ : Type) (inputLen : Circ -> Nat)
    (acceptProb : Circ -> ℝ) where
  estimate : Circ -> ℝ
  err : Nat -> ℝ
  runtime : Nat -> Nat
  fast : Tc0RuntimeShape runtime
  err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
  accurate : ∀ C : Circ, |estimate C - acceptProb C| <= err (inputLen C)
```

From `lean/SettlementDialShadow.lean:115-125` (`SepTC0Hyp`, the
`∀ d c` + size-guard sharpening; docstring at lines 109-114: "For
every depth bound `d` and size exponent `c`: a deterministic estimate
function at depth `d`, an error sequence tending to 0, a runtime in
`Tc0RuntimeShape`, and accuracy on circuits of size at most
`(inputLen C)^c`"):

```lean
structure SepTC0Hyp (CircD : Nat -> Type)
    (inputLen size : ∀ d, CircD d -> Nat)
    (acceptProb : ∀ d, CircD d -> ℝ) where
  estimate : ∀ (d c : Nat), CircD d -> ℝ
  err : ∀ (d c : Nat), Nat -> ℝ
  runtime : ∀ (d c : Nat), Nat -> Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d), size d C ≤ (inputLen d C) ^ c ->
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)
```

Reading of the target used for every verdict below: the estimator is
deterministic (a function `CircD d -> ℝ`, no randomness, no oracle);
quantifiers are `∀ d c` with per-`(d,c)` constants allowed in
`Tc0RuntimeShape` and `err`; accuracy must hold for ALL circuits of
depth `d` and size at most `n^c` (no wire, gate-count, balance, or
composition restriction beyond that size cap); inputs are uniform
(`acceptProb` is the uniform acceptance probability); the output is
an estimate within `err(n) -> 0`, not a promise decision.

Randomized-only flag: Monte Carlo sampling estimates acceptance to
additive `o(1)` in polynomial time (dial_11 MODEL section). Every
randomized result below is flagged and does not inhabit the field.

## 2. PER-CANDIDATE VERDICTS (opened quotes; math notation flattened where the fetch flattened it)

### C1. Hatami-Hoza-Tal-Tell, FOCS 2021 / ECCC TR21-002 - RESTRICTED (wires at most n^{1+delta})

Opened quote (FOCS extended-abstract PDF, Theorem I.1, fetched and
text-extracted this room): "For any d in N and delta <= 200^{-d},
there exists a polynomial-time computable epsilon-PRG for the class
of LTF circuits of depth d with at most n^{1+delta} wires, whose seed
length is O(n^{1-delta}) and whose error is epsilon = 2^{-n^{delta}}."
The same PDF states the seed is "slightly non-trivial (yielding a
CAPP algorithm with running time 2^{O(n^{1-delta})})". Enumerating the
PRG seed gives a deterministic estimator with runtime
`2^{O(n^{1-delta})} * poly(n)`, which fits `Tc0RuntimeShape` at each
fixed `d` (delta(d) > 0 fixed), and error `2^{-n^{delta}} = o(1)`.
Restriction, exact term: WIRES at most `n^{1+delta}` with
`delta <= 200^{-d}`, measured in wires, not gates. A general circuit
of size (gates) at most `n^c` can have `Theta(n^{c+1})` wires (n^c
gates of fan-in Theta(n)), which exceeds the budget for every fixed
`c >= 1` and every fixed `d`. This is the dial_09 banked survivor;
the update this room is the exact constant `delta <= 200^{-d}` from
Theorem I.1 (dial_09 quoted `delta = 2^{-O(d)}` from the author page).
No post-2021 improvement was found: Kumar (ITCS 2025, opened HTML,
section 1.1) still describes HHTT in January 2025 as "the current
best PRG of Hatami, Hoza, Tal, and Tell which (2^{-n^delta})-fools
size-O(n^{1+delta}) TC0 circuits have seed length O(n^{1-delta})"
(quoted with its size/wire wording as returned). Verdict: RESTRICTED,
matches the banked wire-bounded survivor. NOT general.

### C2. Kumar, CCC 2023 (arXiv:2304.02770) - RESTRICTED (GC0(log m) gates)

Opened quote (arXiv abstract and DROPS CCC 2023 landing page, both
fetched): the class is "generalized AC0 circuits comprised of
arbitrary unbounded fan-in gates which only need to be constant over
inputs of Hamming weight >= k (up to negations of the input bits),
which we denote GC0(k)", including "biased LTFs like the k-OR
(outputs 1 iff >= k bits are 1)". Application 3, verbatim: "There is
a seed length O((log m)^{d-1} log(m/epsilon) log log(m)) pseudorandom
generator against size-m depth-d GC0(log m) circuits, matching the
AC0 lower bound of Hastad up to a log log m factor". Restriction,
exact term: every gate is constant above Hamming weight `log m`;
an arbitrary LTF (for example Maj_n) is not such a gate. This is an
interpolation class strictly between AC0 and TC0, already recorded
in dial_09. Verdict: RESTRICTED (gate class GC0(log m)). NOT TC0.

### C3. Kumar, ITCS 2025 (arXiv:2501.02653) - RESTRICTED (at most n^{.49} THR gates inside AC0)

Opened quote (arXiv abstract, fetched): "We provide the first
nontrivial (and nearly optimal) correlation bounds and PRGs against
size-n^{Omega(log n)} AC0 circuits with either n^{.99} SYM gates
(computing an arbitrary symmetric function) or n^{.49} THR gates
(computing an arbitrary linear threshold function)." Restriction,
exact term: the circuit is an AC0 circuit (AND/OR/NOT plus a THR-gate
BUDGET of at most `n^{.49}` gates in total); it is not an all-threshold
depth-d circuit of size `n^c`. A TC0 circuit with `n^c` threshold
gates (`c >= 1`) exceeds the THR budget by a factor `n^{c-.49}`.
The opened HTML (section 2.1 heading) names the class
`{SYM,THR} o AC0`. Verdict: RESTRICTED (THR-gate budget `n^{.49}`).
NOT general TC0.

### C4. Qin-Yao-Zhao-Zhou, arXiv:2609.21329 (2026) - RESTRICTED (depth two, balance parameter kappa)

Opened quote (arXiv abstract and HTML Theorem 1.1, fetched and
grepped this room): "the generator delta-fools every k-out-of-m
threshold of m halfspaces over {-1,1}^n with seed length
O-tilde(kappa^{6+2eps} log^{6+2eps} m . delta^{-(2+2eps)} log n), for
any arbitrarily small constant eps > 0, where
kappa = min{k, m-k+1}", and the introduction states thresholds of
halfspaces are "a depth-two threshold circuit". Restriction, exact
terms: (i) depth exactly two (one threshold head over `m` LTFs);
(ii) the balance parameter `kappa = min{k, m-k+1}` enters the seed
to the sixth power. For a balanced threshold (`k ~ m/2`,
`m = n^c` halfspaces, error `delta = o(1)`), the seed is
`n^{6c}`-scale, larger than `n`, hence trivial as a PRG and useless
as an estimator runtime. Nontrivial only when `kappa` is polylog in
`m` (the paper's own sentence: "For k = polylog(m), the seed length
of this PRG is polylogarithmic in both m and n", opened HTML).
Scrutinized as the closest 2026 candidate: it does not cover depth
3 or more, and does not cover balanced depth-2 heads at polynomial
size. Verdict: RESTRICTED (depth two + small kappa). NOT general.

### C5. O'Donnell-Servedio-Tan, JACM 2022 (arXiv:1808.04035) - RESTRICTED (intersections of halfspaces only)

Opened quote (arXiv HTML Theorem 1.1, fetched this room): "For all
n, m and delta in (0,1), there is an explicit pseudorandom generator
with seed length poly(log m, 1/delta) . log n that delta-fools the
class of intersections of m halfspaces over {0,1}^n." Restriction,
exact term: the head gate is AND (intersection); arbitrary functions
of the `m` halfspaces are not covered by this theorem. The opened
ICALP 2025 survey table (C13 below, fetched) records the arbitrary-
function Gaussian variant at seed `O(log n + poly(k, 1/epsilon))`
(Chattopadhyay-De-Servedio), which is a different distribution
(C6). Verdict: RESTRICTED (intersection head, depth at most two).

### C6. Yao-Zhao, ICALP 2025 - DOES-NOT-APPLY (Gaussian distribution)

Opened quote (DROPS HTML abstract and Theorem 3, fetched): "we
investigate the PRGs against the functions of degree-d polynomial
threshold functions over Gaussian space. Our main result is an
explicit construction of PRG with seed length poly(k,d,1/epsilon)
.log n that can fool any function of k degree-d PTFs" over
`N(0,1)^n`, with the formal definition quantifying expectation over
the Gaussian distribution. `SepTC0Hyp.acceptProb` is the uniform
Boolean acceptance probability. Verdict: DOES-NOT-APPLY (different
input distribution; also two-layer function-of-PTFs shape only).

### C7. Limaye-Srinivasan-Srinivasan, MFCS 2025 - RESTRICTED (single bottom 3-PTF layer under ACC0)

Opened quote (DROPS HTML, Theorem 1 informal and Theorem 20,
fetched): "a deterministic algorithm for counting the number of
satisfying assignments of a given polynomial-sized
ACC0 o 3-PTF circuit with savings Omega(n^eps) where eps depends on
the depth of the circuit", with Theorem 20 stated for parameters
`(n, s, M)` with "`s <= 2^{n^{eps(d)}}`, `M <= 2^{n^{delta}}`"
(wires `s`, PTF bit-complexity `M`, depth `d` of the ACC0 part) and
runtime `O*(2^{n - n^{eps(d)}})`, counting EXACTLY (error 0).
Scrutinized as the strongest exact-counting candidate: runtime fits
`Tc0RuntimeShape` and accuracy is exact, but the class is a
composition shape - one layer of degree-3 PTFs at the BOTTOM, ACC0
gates above, no threshold layers in between or repeated. A general
depth-d TC0 circuit (threshold gates at every layer) is outside this
class for every `d >= 2`. Verdict: RESTRICTED (bottom-layer-only
composition ACC0 o 3-PTF). NOT general TC0.

### C8. Tamaki, 2025 (Springer chapter) - RESTRICTED (depth two, sub-quadratic gate count)

Opened quote (Springer abstract and Theorem 1, fetched): "We
consider depth 2 unbounded fan-in circuits with symmetric and linear
threshold gates. We present a deterministic algorithm that, given
such a circuit with n variables and m gates, counts the number of
satisfying assignments in time
2^{n - Omega((n / (sqrt(m) . poly(log n)))^a)} for some constant
a > 0. Our algorithm runs in time super-polynomially faster than
2^n if m = O(n^2 / log^b n)." Exact counting (error 0) at depth two.
Restriction, exact term: with `m = n^c` gates the saving exponent is
`Theta(n^{a(1-c/2)} / polylog)`, which is `o(1)` (no saving) for
`c >= 2`. General depth-2 TC0 at size `n^c`, `c >= 2`, and all
depth >= 3 are outside. Verdict: RESTRICTED (depth two and
`m = O(n^2 / log^b n)`).

### C9. Servedio-Tan, APPROX/RANDOM 2021 - RESTRICTED (single PTF, depth one)

Opened quote (proceedings PDF fetched and text-extracted this room,
Theorem 1): "There is a deterministic algorithm for
epsilon-approximate counting n-variable degree-d PTFs over Boolean
space that runs in time exp(2^{O(d sqrt(log(d/epsilon)))}) .
n^{2^{O(d)}} . poly(1/epsilon)" (exponent flattening as extracted).
Restriction, exact term: a SINGLE degree-d polynomial threshold
function (depth one; the earlier De-Diakonikolas-Servedio CCC 2014
juntas-of-degree-2-PTFs result was located only as SEARCH-TEXT, see
Receipts, and is not relied on). Depth-one accuracy does not compose
to depth `d >= 2` threshold circuits in any opened source found.
Verdict: RESTRICTED (depth one).

### C10. Lyu, CCC 2022, and Braverman (k-wise independence) - RESTRICTED (AC0 gates only)

Opened quote (DROPS CCC 2022 landing page, fetched): "We give PRG
for depth-d, size-m AC0 circuits with seed length
O(log^{d-1}(m) log(m/epsilon) log log(m))" (Lyu). The opened Kumar
ITCS 2025 HTML contrasts this directly: Lyu's construction "fools
polysize AC0 circuits", whereas HHTT fools TC0 only at
`O(n^{1+delta})` size - the stark contrast is the paper's stated
motivation. Braverman's polylogarithmic-independence result appears
in the opened Lyu bibliography as "Polylogarithmic independence
fools AC0 circuits" - again AC0. ThR gates break the switching-lemma
route: no opened source fools general TC0 by `k`-wise independence
with `k = polylog(n)`, and the small-bias negative result C12 closes
the neighbouring structured-space route. The direct CACM fetch of
Braverman failed (Receipts); the verdict rests on the opened Lyu and
Kumar texts. Verdict: RESTRICTED (gate set AND/OR/NOT; no THR gates).

### C11. Tell, STOC 2018 (quantified derandomization) - DOES-NOT-APPLY (promise problem, not an estimate)

Opened quote (arXiv HTML introduction, fetched): the algorithm
takes a circuit "with depth d and n^{1+exp(-d)} wires, runs in
almost-polynomial-time, and distinguishes between the case that C
rejects at most 2^{n^{1-1/5d}} inputs and the case that C accepts at
most 2^{n^{1-1/5d}} inputs". This distinguishes near-constant
circuits only; it outputs no estimate of `acceptProb C` within
`o(1)` for circuits of intermediate acceptance. It is the quantified
relaxation, strictly weaker than `accurate`. Verdict: DOES-NOT-APPLY
(different task; also wire-bounded `n^{1+exp(-d)}`).

### C12. Derksen-Ivanov-Lee-Viola, CCC 2024 - DOES-NOT-APPLY (negative result on small-bias spaces)

Opened quote (arXiv abstract, fetched): "small-bias, even perturbed
with noise, does not fool several classes of tests better than
bounded uniformity. We prove this for threshold tests, small-space
algorithms, and small-depth circuits", and item 3 "rule[s] out a
popular paradigm for constructing pseudorandom generators,
originating in a 1989 work by Ajtai and Wigderson". This refuses the
structured-sample-space route (small-bias / bounded independence
plus noise) for threshold tests at the stated parameters; it is not
an inhabitant. Verdict: DOES-NOT-APPLY (negative).

### C13. Andrews, CCC 2025 (algebraic pseudorandomness in VNC0) - DOES-NOT-APPLY (arithmetic model)

Opened quote (DROPS HTML abstract, fetched): "Unconditionally, we
construct a VNC0-computable generator that hits arithmetic circuits
of constant depth and polynomial size" for polynomial identity
testing over a field (the generator hits every nonzero constant-depth
arithmetic circuit; correctness is annihilator-ideal membership, the
Sylvester-Gallai lineage in algebraic form). The target field is
Boolean acceptance probability under the uniform distribution; a
hitting set for nonzero polynomials is a different model with no
`acceptProb` estimate. Verdict: DOES-NOT-APPLY (arithmetic hitting
set, not Boolean approximation).

### C14. Randomized Monte Carlo (dial_11, internal) - DOES-NOT-APPLY (randomized only)

Dial_11 MODEL: "Monte Carlo (randomized) acceptance estimation to
additive o(1) is trivial in poly time (sample O(n^omega(1)) uniform
inputs, Chernoff)." Flagged per brief: randomized-only, hence
outside the deterministic `estimate` field. The gap is exactly the
deterministic uniform construction cost (dial_11 section 2
equivalence with `SepTC0Hyp`).

## 3. VERDICT TABLE

| # | Candidate (venue, year) | Exact class | Seed / runtime | Error | Verdict vs SepTC0Hyp.accurate |
|---|---|---|---|---|---|
| C1 | HHTT, FOCS 2021 | depth-d LTF, wires <= n^{1+delta}, delta <= 200^{-d} | seed O(n^{1-delta}); enum. 2^{O(n^{1-delta})} | 2^{-n^delta} | RESTRICTED (wire budget) |
| C2 | Kumar, CCC 2023 | depth-d size-m GC0(log m) | seed O((log m)^{d-1} log(m/eps) log log m) | eps | RESTRICTED (GC0(log m) gates) |
| C3 | Kumar, ITCS 2025 | AC0 with n^{.49} THR gates (or n^{.99} SYM) | PRG via correlation bound (seed formula not in abstract) | eps | RESTRICTED (THR-gate budget) |
| C4 | Qin et al., arXiv 2026 | depth-two k-out-of-m thresholds of halfspaces | seed O-tilde(kappa^{6+2eps} log^{6+2eps} m delta^{-(2+2eps)} log n) | delta | RESTRICTED (depth two, small kappa) |
| C5 | OST, JACM 2022 | intersections of m halfspaces | seed poly(log m, 1/delta).log n | delta | RESTRICTED (AND head) |
| C6 | Yao-Zhao, ICALP 2025 | functions of k degree-d PTFs, Gaussian | seed poly(k,d,1/eps).log n | eps (Gaussian) | DOES-NOT-APPLY (distribution) |
| C7 | Limaye et al., MFCS 2025 | ACC0 o 3-PTF, s <= 2^{n^{eps(d)}}, M <= 2^{n^delta} | exact count O*(2^{n-n^{eps(d)}}) | 0 (exact) | RESTRICTED (bottom layer only) |
| C8 | Tamaki, 2025 | depth-2 SYM/THR, m gates | exact count 2^{n-Omega((n/(sqrt(m) polylog n))^a)} | 0 (exact) | RESTRICTED (depth two, m = O(n^2/log^b n)) |
| C9 | Servedio-Tan, 2021 | single degree-d PTF | poly-time scheme (Thm 1, opened) | eps | RESTRICTED (depth one) |
| C10 | Lyu 2022; Braverman; k-wise | depth-d size-m AC0 | seed O(log^{d-1} m log(m/eps) log log m) | eps | RESTRICTED (no THR gates) |
| C11 | Tell, STOC 2018 | LTF depth d, wires n^{1+exp(-d)} | almost-polynomial time | promise only | DOES-NOT-APPLY (quantified) |
| C12 | Derksen et al., CCC 2024 | small-bias tests | n/a (negative) | n/a | DOES-NOT-APPLY (negative) |
| C13 | Andrews, CCC 2025 | constant-depth arithmetic circuits over a field | VNC0-computable hitting set | hitting, not approximation | DOES-NOT-APPLY (model) |
| C14 | Monte Carlo (dial_11) | all circuits | poly(n), randomized | o(1) w.h.p. | DOES-NOT-APPLY (randomized) |

INHABITS-GENERAL hits: none. The three closest candidates were
scrutinized individually: C1 fails only on the wire term
(`Theta(n^{c+1})` wires at size `n^c` vs budget `n^{1+200^{-d}}`);
C7 fails only on composition shape (threshold/PTF gates in lower
layers only, ACC0 above, never threshold-over-threshold at depth
>= 2); C4 fails on depth (exactly two) and on balance (seed
superlinear in `m` once `kappa = Theta(m)`). No averaging across
candidates was used: each restriction is independently fatal to the
`forall d c` quantifier.

## 4. GAP ANALYSIS (regime remaining uninhabited after the literature)

After all opened sources, the following regime of
`SepTC0Hyp.accurate` has no deterministic estimator in the opened
literature, stated exactly:

(G1) General wire regime, every fixed depth d >= 2 and every fixed
size exponent c >= 1: depth-d LTF circuits of size (gates) at most
`n^c` with wire count in `(n^{1+200^{-d}}, Theta(n^{c+1})]`. Such
circuits exist for every `c >= 1` (for example `n^c` gates of fan-in
`Theta(n)`), and no opened result estimates their acceptance within
`o(1)` deterministically in time `2^{n-n^{Omega(1)}}`. C1 stops at
the left endpoint of this interval; C11 stops (promise only) at
`n^{1+exp(-d)}` wires; C2/C3/C10 change the gate class instead.

(G2) Depth >= 3 with threshold gates at more than one layer: C7
covers exactly one PTF layer at the bottom under ACC0; C9 covers one
PTF total; no opened result covers THR-over-THR-over-THR composition
at polynomial size, which is the `d >= 3` core of the target field.

(G3) Depth two at general polynomial size and balanced head: C8
savings vanish for gate count `m = n^c` with `c >= 2`
(saving exponent `a(1-c/2) <= 0`); C4 seed exceeds `n` once
`kappa = Theta(m)`, `m = n^c`, which includes balanced majority-of-
halfspaces heads at `c >= 1`. Depth-two general TC0 at size `n^c`
(`c >= 2`) is therefore also uninhabited in the opened literature,
except under the small-kappa / sub-quadratic-gate restrictions.

(G4) Gate-budget spillover: AC0 circuits with more than `n^{.49}`
THR gates (C3), and GC0(log m) is not the obstruction here since
arbitrary LTF gates are allowed in the target (C2 is the converse
restriction). Any `n^c`-size TC0 circuit with `c >= 1` has its THR
gates above the C3 budget unless it is AC0-shaped.

(G5) Determinism itself: every poly-time `o(1)` estimator found is
randomized (C14) or promise-only (C11) or Gaussian (C6) or arithmetic
(C13). The deterministic white-box construction cost inside
`Tc0RuntimeShape` remains the exact dial_11 term, unchanged by this
search.

In one sentence: the uninhabited regime is deterministic uniform
estimation for depth-d (`d >= 2`) threshold circuits of size at most
`n^c` (`c >= 1`) whose wire count exceeds `n^{1+200^{-d}}` (equivalently,
all-layer threshold composition at polynomial size, and balanced
depth-two heads at gate count `n^c`, `c >= 2`).

## 5. DOPPLER FIELDS

Counting rule: N = number of distinct named accurate-field
obstruction terms, where a term is a named restriction in an opened
regime separating it from `SepTC0Hyp.accurate` (forall d c,
size <= n^c, deterministic, uniform, estimate-not-promise). Terms
refined but not replaced are counted once.

- N_before (banked dial_01/09/11 records): 4 terms - (i) wire-budget
  term `wires <= n^{1+delta(d)}` vs `Theta(n^{c+1})`; (ii) fixed-d
  degeneration term `delta(d) -> 0` as `d` grows; (iii)
  deterministic-uniform-construction term (randomized Monte Carlo
  excluded); (iv) structured-space independence/small-bias
  composition term.
- N_after (this search): 10 terms - (i) wire-budget term, refined to
  `delta <= 200^{-d}` exact constant (C1 Thm I.1, opened) and still
  called current-best for TC0 in January 2025 (C3, opened);
  (ii) fixed-d degeneration term (unchanged); (iii)
  deterministic-uniform-construction term (unchanged, C14);
  (iv) small-bias/independence term, now closed negatively for
  threshold tests by C12 (opened abstract) - term persists as a
  refusal, not a route; (v) GC0(log m) gate-class term (C2);
  (vi) THR-gate-budget term `n^{.49}` inside AC0 (C3, new);
  (vii) depth-two-only term (C4, C8, new as exact statements);
  (viii) balance term `kappa = min{k, m-k+1}` in the seed exponent
  (C4, new); (ix) bottom-layer-composition term ACC0 o 3-PTF with
  `s <= 2^{n^{eps(d)}}`, `M <= 2^{n^delta}` (C7, new);
  (x) model/promise terms: Gaussian-vs-uniform (C6), arithmetic
  hitting-vs-Boolean estimate (C13), quantified-promise-vs-estimate
  (C11) - counted as one combined model term per the rule above
  (three named sub-terms, one counted slot).
- Net: +6 spawned (vi, vii, viii, ix, plus the C6/C13/C11 model
  distinctions made exact this room against the banked records;
  (i) refined, (iv) negatively closed as a route); 0 closed in the
  general regime; zoom depth +3 (wires -> gate budget -> composition
  shape -> model); error_named yes (exact failing terms:
  wire-exponent gap `c - 200^{-d} > 0` for `c >= 1`; Tamaki saving
  exponent `a(1-c/2) <= 0` for `c >= 2`; Qin seed `kappa^{6+2eps}`
  superlinear in `m` at `kappa = Theta(m)`; MFCS25 class excludes
  threshold-over-threshold at every `d >= 2`).
- ETA: undefined (general-regime closure rate remains 0; no
  INHABITS-GENERAL candidate found).

## STOP

No opened 2019-2026 source inhabits `SepTC0Hyp.accurate` in the
general regime. The banked HHTT wire-bounded survivor (dial_09)
stands, with its wire constant sharpened to `delta <= 200^{-d}`
(Theorem I.1, opened this room) and its current-best status
confirmed as of January 2025 by an opened primary text (Kumar ITCS
2025). Every 2023-2026 advance found is restricted by exactly one
of: GC0(log m) gates, `n^{.49}` THR-gate budget inside AC0, depth
two with small balance parameter, a single bottom PTF layer under
ACC0, single-PTF depth one, AC0 gate set, Gaussian inputs,
arithmetic hitting sets, or quantified promise. The remaining
uninhabited regime is (G1)-(G5) above. No Lean skeleton was written:
no found result has the `forall d c` + size-guard accurate-field
shape without an extra restriction term, so there is no clean
statement shape worth binding beyond the restricted bundles already
in `SettlementDialShadow.lean` (records-only per brief). No P=NP or
P!=NP claim.

## Receipts

- HEAD at start `65b181ae`; this commit adds only
  `papers/loop_watson_tc0est_01.md` (sister dirty files untouched).
- Opened sources fetched this room (text actually returned and used):
  HHTT FOCS extended-abstract PDF (ieee-focs.org, downloaded and
  text-extracted; Theorem I.1 quoted) - note the Hoza author page
  fetch returned without the specialist abstract text, so the PDF
  was used instead; Kumar CCC 2023 arXiv abstract + DROPS landing
  page; Kumar ITCS 2025 arXiv abstract + full HTML (section 1.1
  HHTT-current-best sentence and section 2.1 class heading quoted);
  Qin et al. arXiv:2609.21329 abstract + HTML (Theorem 1.1 and
  depth-two sentence quoted, grepped from the fetched HTML);
  OST arXiv:1808.04035 HTML (Theorem 1.1 quoted); Yao-Zhao ICALP
  2025 DROPS HTML (abstract, Theorem 3/20, prior-work table
  quoted); Limaye-Srinivasan-Srinivasan MFCS 2025 DROPS HTML
  (Theorem 1 informal, Theorem 20 parameters quoted); Tamaki 2025
  Springer chapter page (abstract and Theorem 1 quoted);
  Servedio-Tan APPROX/RANDOM 2021 DROPS landing page + proceedings
  PDF (Theorem 1 text-extracted); Lyu CCC 2022 DROPS landing page
  (abstract and Braverman bibliography entry quoted); Tell STOC
  2018 arXiv HTML (introduction quoted); Derksen-Ivanov-Lee-Viola
  CCC 2024 arXiv abstract; Andrews CCC 2025 DROPS HTML (abstract
  quoted).
- Fetch failures recorded: `dl.acm.org/doi/fullHtml/10.1145/3460532`
  (Fooling Polytopes, JACM full text) - fetch failed, arXiv HTML
  used instead; `cacm.acm.org` Braverman k-wise page - fetch failed,
  verdict rests on opened Lyu/Kumar texts; `computer.org` De et al.
  CCC 2014 page - empty return, and the ECCC TR2013/171 download
  returned HTML not PDF (invalid PDF header on extraction); that
  candidate is therefore SEARCH-TEXT only and is not relied on for
  any verdict (C9 rests on the opened Servedio-Tan 2021 PDF).
- Build: none (records-only room; no Lean file written, so no
  wrapper build to run).
