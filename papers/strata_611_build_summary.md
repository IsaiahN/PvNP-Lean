# s = 6-11 strata builds at n = 10: build summary

NO P VS NP CLAIM. Toy stratum content; the filters are never verdicts.

## Outcome

**COMPLETE: all six strata s = 6..11, 12/12 modules each, 72/72 oleans verified**
(exists, nonzero, newer than the source `.lean`). No kill, no watchdog breach.

| stratum | modules verified | watched builds banked | elapsed (this run) | peak lean WS | min free RAM |
|---|---|---|---|---|---|
| s=6 | 12/12 | 11 (Chunks0 + Defs pre-banked) | 686 s | 2.82 GB | 27.81 GB |
| s=7 | 12/12 | 11 (Defs built as a dependency) | 829 s | 2.76 GB | 27.90 GB |
| s=8 | 12/12 | 11 | 899 s | 3.32 GB | 27.38 GB |
| s=9 | 12/12 | 11 | 1,051 s | 3.62 GB | 25.62 GB |
| s=10 | 12/12 | 11 | 1,221 s | 3.94 GB | 24.76 GB |
| s=11 | 12/12 | 11 | 1,385 s | 4.37 GB | 23.94 GB |

Per stratum the 12 modules are: Defs, Chunks0-7 (29 decides total: 4 x 7 + 1),
Scan, Asm, Bind.

- **Total elapsed (watched builds): 6,071.8 s = 1.69 h.**
- **Peak lean working set: 4.37 GB** (s=11 Chunks3), 9.7% of the 45 GB ceiling.
- **Minimum free RAM: 23.94 GB**, 11.9 GB above the 12 GB floor.
- **Kills: 0.** The watchdog (3 s sampling, kill at WS > 40 GB or free < 12 GB) never fired.

## Readings vs the feasibility note's estimates

- Memory estimate `<= ~6 GB` per chunk: confirmed and lower - measured per-file peaks
  were 1.49-4.37 GB, rising monotonically with s.
- `~23 s/decide` at s=6 scaled to the higher strata: the elapsed figures track
  leaf_evals (200 -> 430) closely; s=11 Chunks1 was the single slowest file (219.8 s).
- The `>= 64 GB` envelope: refuted as a memory requirement on this machine. The
  build fits in < 5 GB of lean working set with > 23 GB free throughout.

## Banked negative (a refuted expectation, not adjusted)

The published emitter `gen_scan_stratum10_lean.py` built the Scan proof term
**left-nested** (`<<...<w0,w1>,w2>...>`), but `ReceiptRung<s>wFull` is a
right-associative `∧` chain. The first `Rung6wScan` build failed:

```
error: LeanReceipts/Rung6wScan.lean:55:3: Insufficient number of fields for
  `And.intro` constructor ... 2 were provided
```

No olean was produced for that attempt. The emitter was corrected to emit the
right-nested chain (`<w0, <w1, ... <w27, w28>...>>`) and only the six
`Rung<s>wScan.lean` files were re-emitted; the already-built chunk oleans were
untouched. All six Scan files then built. This is recorded as the negative it is:
the emitter's Scan shape was wrong for 29-way conjunctions, and the chunk files
were unaffected.

## Remaining work

None. All six strata are built and banked. This lane does not stamp the transfer
record; the main session does.
