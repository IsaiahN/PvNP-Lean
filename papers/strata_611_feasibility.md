# s = 6-11 strata builds at n = 10: feasibility note

NO P VS NP CLAIM. Toy stratum content; the filters are never verdicts.

## 0. The task as framed vs the record

The task frame: "the s = 6-11 strata builds at n = 10 (OPEN, AWAITING TAKER);
this machine previously KILLED these builds, recorded at 41.6 / 40.6 / 31.6 /
20.4 GB."

The record does not support the second clause as stated. The four recorded
kills belong to a *different* decide class:

| reading | object | source |
|---|---|---|
| 41.6 GB, killed at 45 min | `List.eraseDups` over a >2,000-element list (the original whole-dedup decide) | docs/verification.html §3; record Run 796 |
| 40.6 GB | `B5QS2Datum8s2Base`'s single heavy decide `orPairs8s2.eraseDups = restRows8s2D` (Run 735, killed at the 12 GB floor breach) | record Run 735 |
| 31.6 GB | the reconstruction `orPairs8s2 = orPairs8s2Lit` | record Run 796 |
| 20.4 GB | the reconstruction `orPairs8s2Lit.eraseDups = restD` | record Run 796 |

All four are whole-list equality / `eraseDups` decides in the s=2 datum chain at
n=8 - the class the verification page marks **Banned**. The s=6-11 strata builds
were **never attempted** on this machine: Run 806 reclassified the batch as
published pattern replication and stood the campaign down, and Run 809b handed
it off ("OPEN AWAITING TAKER"). The `>= 64 GB machine` envelope line is a
conservative projection for the *time* envelope and headroom, not a measured
strata-build memory wall.

The strata generator (`gen_scan_stratum10_lean.py`) emits no `eraseDups` and no
whole-list equality: its only decides are the chunk `rfl`s over `wCheck`, i.e.
`List.any` + `foldl` + `decide (load ≤ 1)` over short point lists - the
verification page's **safe class** ("List.all with bool compares").

## 1. The prerequisite check: PASS

Run 816's table is the prerequisite (the bool-semantics caveat voided by it).
Two independent halves, both re-run here:

(a) The certificate, at the smallest rung, by rung_n10.py's own greedy.
`rung_n10.py` resets `A = []` at every rung, so the s=6 rung is independent of
the others. Re-running exactly its s=6 iteration (the same exec'd head of
run177_toy_witness.py, the same LP-then-MILP loop):

```
s=6: WITNESS (nu* = 7.0 > 6) | A size 47 (ON 34, OFF 13)
   sep (7): 0100100000 1000001000 1010010010 1010100001 1011000000 1011001100 1100100100
BANKED: sep (7): the same seven points; on 34 off 13 A size 47
RUNG-N10-S6-REPRODUCES
```

The A size 47 is Run 816's banked figure; the 7 separated points are the
`s+1` packing invariant.

(b) The scan invariant, independently re-derived (a from-scratch verifier, no
banked code imported) over all 3^10 = 59,049 patterns per stratum, from the
run-194 certificate in `n10_strata.json`:

```
s=6:  labels=True sub=True scan_fails=0 max_load=1 total=7>6  size=20 vs 14 size_ok=False
s=7:  labels=True sub=True scan_fails=0 max_load=1 total=8>7  size=23 vs 16 size_ok=False
s=8:  labels=True sub=True scan_fails=0 max_load=1 total=9>8  size=30 vs 18 size_ok=False
s=9:  labels=True sub=True scan_fails=0 max_load=1 total=10>9 size=34 vs 20 size_ok=False
s=10: labels=True sub=True scan_fails=0 max_load=1 total=11>10 size=38 vs 22 size_ok=False
s=11: labels=True sub=True scan_fails=0 max_load=1 total=12>11 size=43 vs 24 size_ok=False
PREREQ-OK
```

This reproduces `n10_strata10_maps.json` exactly (the corrected bool-semantics
maps; the string-literal `n10_scan_maps.json` with max load 0 stays void). The
size-bound failure is the record's own residual (i): these strata are WCert
mass-only members, not PackingCert members.

## 2. Peak-memory estimate

Measured anchor on this same machine: the `Rung12wC*` chunk files (n=16, s=12,
18 ON + 33 OFF = 51 points x 16 bits = 816 lit-evals per leaf, 2048 leaves per
decide, 4 decides per file) landed on 2026-12-13 with a **~4-6 GB peak per
file** (recorded in `Rung12wC0.lean`'s own header: "the ~4-6 GB peak retires
the 47 GB single-process profile"). Their oleans are on disk.

The n=10 strata chunks are strictly cheaper per leaf:

| stratum | leaf_evals = (off+sep)*10 | vs the Rung12w leaf (816) |
|---|---|---|
| s=6 | 200 | 0.25x |
| s=7 | 230 | 0.28x |
| s=8 | 300 | 0.37x |
| s=9 | 340 | 0.42x |
| s=10 | 380 | 0.47x |
| s=11 | 430 | 0.53x |

All six are at or below half the per-leaf cost of a file that peaked at 4-6 GB.
Derived peak per chunk file: <= ~6 GB. Verdict: **FEASIBLE on memory** - a
single decide sits far under the 45 GB ceiling, leaving free RAM well above the
12 GB floor (free RAM at the start of this run: ~32 GB of 57.2 GB total).

The real constraint is TIME, not memory: 29 decides per stratum x 6 strata =
174 decides (the envelope page: ~12-29 h of kernel time serial).

## 3. What was run

YES - one chunk, the smallest (s=6), serially, under a memory watchdog
(sampling every 3 s, kill thresholds: 40 GB working set, 12 GB free). The
toolchain: Lean 4.36.0 / Lake 5.0.0 in `C:\Users\Admin\.elan\bin`, the project
`PvNP-Lean\lean` (mathlib + FormalPapers already materialized).

Note on `-j 1`: Lake 5.0.0 rejects `-j` ("unknown short option '-j'"). The
build was serial by construction instead - one target with a linear import
chain (`Statement -> Rung6wDefs -> Rung6wChunks0`); the watchdog observed at
most one `lean` process at a time.

The s=6 files were emitted by the published emitter
(`gen_scan_stratum10_lean.py`, `gen(6, ...)` only) into
`PvNP-Lean\lean\LeanReceipts` (the emitter's hard-coded ROOT,
`LeanReceipts\LeanReceipts`, is stale: `Rung12Assembly` lives in the other
tree). 12 files written (Defs, Chunks0-7, Scan, Asm, Bind). Then:

```
lake build LeanReceipts.Rung6wChunks0
  [2/7] Replayed LeanReceipts.Statement
  [4/7] Built LeanReceipts.Rung6wDefs (938ms)
  [6/7] Built LeanReceipts.Rung6wChunks0 (91s)
  Build completed successfully (7 jobs).   exit 0
```

Verified by the OLEAN, not the exit code:
`Rung6wChunks0.olean`, 6,760 bytes, 2026-12-14 04:31:04 (and
`Rung6wDefs.olean`, 221,008 bytes, 04:29:33).

### The readings (per object, never averaged)

| object | reading |
|---|---|
| `Rung6wDefs` | 938 ms; olean 221,008 B |
| `Rung6wChunks0` (4 decides: `wchunk6_0..3`) | 91 s wall; olean 6,760 B |
| peak lean working set (whole build) | **2.43 GB** |
| minimum free RAM during the build | **~28.9 GB** (of 57.2 GB) |
| kills | none |

Against the constraints: 2.43 GB is 5.4% of the 45 GB ceiling; free RAM never
approached the 12 GB floor. Against the derived estimate (section 2, <= ~6 GB):
confirmed, and lower - the s=6 chunk is the cheapest of the six.

DERIVED (not measured for the other files): ~23 s per decide here; at 174
decides that is roughly 1-2 h of serial kernel time for the whole s=6-11 batch,
plus the Asm/Bind light modules. This is consistent with a batch that fits on
this machine in a session, and it refutes the `>= 64 GB` envelope as a *memory*
requirement - the 64 GB line is about the time/headroom projection, and the
machine's measured memory walls (the 41.6/40.6/31.6/20.4 GB kills) were all in
the banned `eraseDups` class that this route never enters.

## 4. The banked reading

One chunk of the s=6 stratum at n=10 built and landed on the i5-6500 / ~56 GB
machine: `Rung6wChunks0.olean` (4 kernel decides over 2048 leaves each, 200
lit-evals per leaf), 91 s, peak 2.43 GB, min free ~28.9 GB, no kill. The
prerequisite reproduced (the rung_n10 s=6 certificate and the full 3^10 scan).
The remaining 173 decides are uneventful mechanical replication under the same
profile, standing OPEN AWAITING TAKER pending the user's call.

