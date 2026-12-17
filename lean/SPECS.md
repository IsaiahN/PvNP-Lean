# The Lean lane - the spec inventory

Every substantive specification in this lane, with its verified OLEAN (sha256, first 16 hex) and its grade. The grades follow the two-grade rule: the corridor's OWN theorems at `[propext, Quot.sound]` or cleaner, the UPSTREAM allowlist `[propext, Classical.choice, Quot.sound]` INHERITED and never merged.

| spec | what it proves (the short form) | OLEAN | grade | run |
|---|---|---|---|---|
| `CryptoChainSpec` | the forward chain OWF -> PRG -> PRF -> PKC stated; the composed default chain; the toy instances | `4C0675FA1372B5F2` | the capstone's axiom profiles EMPTY | 1390 |
| `OwfAcceptSpec` | the fake-detection ledger: every kill an admission test; the genuine candidate admitted, the named fakes refused | `53A14F30CA1D1BBB` | local clean | 1390 |
| `MatingSpec` | the witness-forward engine mated to the acceptance layer; MEASURED 16/16 admitted, 0/16 of the affine sample | `F2A3A41FDA082CF6` | local clean | 1391 |
| `HillAssemblySpec` | the HILL correspondence face at `Iff.rfl`; `HillCrossing`/`GgmCrossing` priced with refuters; the consumption shapes proved; the toy capstone | `1702D6E85E2364FA` | local `[propext, Quot.sound]` or cleaner; upstream inherited separately | 1396 |
| `GgmTreeSpec` | the GGM tree + PRF defined; the hybrid expansion; the distinguisher telescope PROVED; the hybrid bound priced | `17CAD1A89027B8F2` | local clean; upstream inherited separately | 1397 |
| `ChshToySpec` | the CHSH template: `|S| <= 2` for every finite LHV strategy PROVED; attained; the PR violator proved no LHV; Tsirelson priced | `A9838DBC4D556E31` | `[propext]` / `[propext, Quot.sound]` | 1404 |
| `DefaultChainSpec` | the full chain in ONE environment: no name collisions; the abstract companion | `FA074990F775967F` | the abstract companion EMPTY; the full-chain theorems allowlist INHERITED | 1405 |
| `MetaComplexitySpec` | the Liu-Pass shape as a correspondence to the verified K library; the theorem assembled from its two directions; the equivalence priced | `B72CC53D783A60AB` | all 22 at the allowlist INHERITED | 1411 |
| `ToyHillSpec` | the pseudoentropy identity RUNNING: hardcore advantage exactly zero for every predictor; one bit of pseudoentropy per block; the k-fold identity by induction | `36DEA7C072C5001E` | mixed; the finite no-go proved | 1416 |
| `WorldWebSpec` | the five worlds defined; the implication web; one literal link REFUTED; the converses each refuted by their world | `18CCB601AA20DF12` | allowlist inherited on the statement-naming theorems; the Bool toys AXIOM-FREE | 1420 (renamed 1421) |
| `AcceptMatingSpec` | the acceptance layer mated with the toys at `Iff.rfl`; the kills discharged; KILL-3's non-redundancy witnessed; the arity gap priced | `0A303050609BA4E6` | `[propext]` / `[propext, Quot.sound]` | 1445 |
| `ArityAcceptSpec` | the kills typed at PRG arity [pairs] and PRF arity [keyed]; `KeyedEscape`'s converse DISPROVED; the arity gaps named | `3F487684E542CD18` | nothing at the allowlist grade | 1446 |
| `PrfKill2Converse` | the keyed sectionwise condition is SUFFICIENT ONLY, NOT NECESSARY [an explicit `gapFamily` witness] | `8954677C90290DE9` | `[propext, Quot.sound]` | 1447 |
| `PrgKill2Converse` | the pair sectionwise condition is SUFFICIENT ONLY, NOT NECESSARY [the `gapPair` witness] - the product structure does not change the answer | `E6466CE6870C0D5D` | `[propext, Quot.sound]` | 1478 |
| `ExactCharacterization` | the exact iff forms of the keyed and pair kills - the ALLOWLIST forward halves and the CLEAN backward halves in one file, never merged | `B0A3EBB8D9F0F962` | the clean halves AXIOM-FREE; the forward halves at exactly `[propext, Classical.choice, Quot.sound]` | 1480 |
| `TwoCurrencies` | NO scalarization is faithful to both coordinate orders; the Pareto order is a partial order and NOT total; the toy world where the sum gets it wrong | `B8025AA4ED9424CD` | EMPTY almost everywhere; `[propext]` on two theorems only | 1493 |
| `Flattening` | the flattened run [ask the envelope, replay offline] returns the SAME OUTPUT as the adaptive run for every oracle; nonadaptivity stated precisely; the envelope arithmetic proved; the toy exhibits the price [adaptive 2 queries, flattened 3] and covers all 8 oracles | `C6EFEA330EC7FB1D` | 2 no axioms, 21 [propext], 29 [propext, Quot.sound], 0 Classical.choice, 0 sorryAx | 1495 |
| `UniversalToy` | ROOM G INWARD: ONE uniform proof object over all 8 oracles of the Flattening toy; the enumerative schemaProof written and REFUSED; the verifier checks a supplied object and cannot author it | `C699F956E70B25DD` | all 15 audited declarations [propext, Quot.sound], 0 Classical.choice, 0 sorryAx | 1503 |
| `MalignToy` | the malign-ensemble BridgeSpec companion: the ENSEMBLE {0..4} is MALIGN FOR EVERY AFFINE MACHINE at c = 1/2 [49 forms, tight] while THE SOLVER ESCAPES [zero failure, nothing to punish] - the finite-model shape of Room S's structural incompleteness | `AAD3C805B684EF2D` | solver escapes CLEAN [propext, Quot.sound]; the bond theorems at the allowlist INHERITED; 0 sorryAx | 1527 |
| `ZkShapeSpec` | the ZK-BRIDGE kernelized AT THE SHAPE GRADE [ZkShape = OneWayToy, the definitional mating; the Run 1426 audit negative AS A THEOREM: no function separates the two shapes; piTable carries the shape; the admission implies it, never conversely; the grade-split honesty note: the ZK shape carries KILL-1 only] | `BF8703D9EA049B03` | the whole file at the CLEAN grade [propext] / [propext, Quot.sound], 0 sorryAx, 0 Classical.choice | 1528 |
| `TdpAcceptSpec` | the FULL kill trio typed at the TDP arity [keyed permutation + trapdoor, both inversion directions proved, budget kill MEASURED at t = 4 of 7 cells] PLUS the degree-graded companion [polyEval / TdpKillDeg; the d = 1 case IS the backdoor kill, both directions; the toy's exact degree 5, its measured escapes from degree 2 AND degree 4 - the bracket TIGHT] PLUS the declared keyed face [keyLang: eight keyed-affine forms, the trapdoor syntactically excluded; TdpKillKeyed certified on the toy] and the HONESTY THEOREM [toy_key_recoverable: the toy's trapdoor IS recoverable from the public function - the hiding face is a declared convention]; the Fermat-involution toy on ZMod 7 ADMITTED at the five-face admission [capstone non-vacuous]; four fakes refused incl. the Run 1447 gap-family lesson; the exact characterization with a CLEAN backward half and ONE allowlist forward half; the SIX-FACE admission [the degree face the sixth conjunct] | `1D554195CB4A7587` (latest; the six-face admission) | toy_degree5 + tdpKill2_of_section [propext, Quot.sound]; the decide/classical theorems at the allowlist INHERITED; 0 sorryAx | 1505-1521 |

## The strata substrate

`LeanReceipts/Rung6w..Rung11w` [s = 6-11 at n = 10]: 72/72 OLEANs built, verified, banked in `scripts/bank_strata611.jsonl` [Run 1412]. Peak 4.37 GB, 1.69 h serial. The mathematical residuals they do NOT discharge: the size bound fails at every stratum [residual (i), WCert mass-only].

## What the lane does NOT contain

No proof that a OWF exists. No proof that iO exists. No separating invariant. Every heavy crossing is a PRICED HYPOTHESIS with a refuter; the toy worlds are inhabited so the specs are non-vacuous; the chain `cryptomania => OWF => P != NP` is checked as an implication.

P vs NP: OPEN. The kernel is the arbiter.
