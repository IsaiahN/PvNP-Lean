"""The GENERAL ladder campaign, VECTORIZED-PATTERN form (n from argv; run 266). Defaults preserve the n=14 behavior.
The pattern space is 3^14 = 4,782,969 patterns - the naive Python product-enumeration and the
per-element covers() checks of the n=12 scripts do not scale, so the pattern-space work here is
numpy-vectorized: every 3-valued pattern is encoded as TWO uint32 bitmasks (Z = the fixed-'0'
positions, O = the fixed-'1' positions; a star is a bit clear in both). For an input point x
(xb = x's bits taken over STRING positions, position k = bit n-1-k of the index):

    covers(pattern, x)  <=>  (Z & xb == 0)  and  (O & ~xb == 0)          (all-vectorized)

so one covers-COLUMN (a single point against all 4.78M patterns) is two bitwise ops, and the
boolean incidence-matrix (patterns x points) is built point-chunked with each chunk bit-packed
at rest: the full 4.78M x 16384 matrix is 78 GB dense (9.8 GB even bit-packed), so only the
requested columns (the current A's ON/OFF sets) are ever materialized - the peak stays far
under the 8 GB target.

Semantics cross-check BEFORE the n=14 build is trusted: the vectorized covers is checked
against the SCALAR covers() imported from the toy head (run177_toy_witness.py) on a random
sample of (pattern, point) pairs at n=12, plus the index<->string roundtrip and the
packed-matrix roundtrip. Zero mismatches or the run exits.

The LP/MILP interface is the n12 one exactly (packing_lp via linprog, integer_cover via milp
over the sparse incidence, scipy.sparse), with one exact reduction applied before the solver
sees the matrix: patterns covering no ON point are all-zero rows of the incidence (zero
columns of its transpose) - they cannot enter an optimal LP basis and no optimal min-cover
uses them (zero constraint benefit, objective cost 1) - so they are dropped. This is the same
reduction HiGHS presolve would perform internally; the feasible set and the optimal value are
unchanged. The greedy, the verdicts, the JSONL record and the per-s subprocess sweep are the
n12 structure unchanged.
Usage: python rung_n14.py [S0] [S1] [workers]  (default: 1 .. 13, 4)
"""
import os
import subprocess
import gc          # THE RUN-469 MEMORY PATCH: the per-step churn must be returned (run 418's gc patch, re-marked)
"""The greedy is self-contained per-s, so the rungs are independent; the orchestrator spawns
each rung as its own SUBPROCESS (the single-mode run). Children skip the n=12 cross-check
(the parent already ran it) via the RUNG_N14_NOCHECK env flag."""
import sys as _sys
import json as _json
import time as _t
import random as _random
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

src = open('run177_toy_witness.py', encoding='utf-8').read()
head = src.split('say("TOY INSTANTIATION')[0]
exec(head, globals())      # the SCALAR parse_prefix / satisfiable / covers (the cross-check oracle)

NPAR = int(_sys.argv[4]) if len(_sys.argv) > 4 else 14
n = NPAR
OUTPATH = ('record/data/rung_n%d_results.jsonl' % NPAR if NPAR != 14 else 'record/data/rung_n14_results.jsonl')
N = NPAR
N_PAT = 3 ** N             # 4,782,969
N_IN = 1 << N              # 16,384
POW3 = [3 ** k for k in range(N)]
inputs = [format(i, f'0{N}b') for i in range(N_IN)]

T = {}
for i in range(N_IN):
    x = inputs[i]
    t = parse_prefix(x)
    T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
Tarr = np.array([T[x] for x in inputs], dtype=np.int8)
print(f"SAT_{N}: ON {int(Tarr.sum())} OFF {N_IN - int(Tarr.sum())}", flush=True)

os.makedirs('record/data', exist_ok=True)


# ---------- the pattern-space encoding: two uint32 bitmasks per pattern ----------
def build_masks(nn):
    """all 3^nn patterns -> (Z, O) uint32 bitmask arrays. Digit order: the digit at 3^k is
    string position k (0 -> fixed '0' -> Z-bit k; 1 -> fixed '1' -> O-bit k; 2 -> '*')."""
    m = 3 ** nn
    idx = np.arange(m, dtype=np.int32)
    Z = np.zeros(m, dtype=np.uint32)
    O = np.zeros(m, dtype=np.uint32)
    for k in range(nn):
        d = (idx // np.int32(3 ** k)) % np.int32(3)
        Z |= (d == 0).astype(np.uint32) << np.uint32(k)
        O |= (d == 1).astype(np.uint32) << np.uint32(k)
    return Z, O


def xmask(x, nn):
    """input bit-string -> bitmask over STRING positions (position k = bit nn-1-k of the index)."""
    i = int(x, 2)
    r = 0
    for k in range(nn):
        r |= ((i >> (nn - 1 - k)) & 1) << k
    return r


def vec_covers_flags(Zm, Om, nn, x):
    """covers(x) against ALL 3^nn patterns in two bitwise ops (one sweep, ~20 ms at n=14)."""
    xb = xmask(x, nn)
    full = (1 << nn) - 1
    return ((Zm & np.uint32(xb)) == 0) & ((Om & np.uint32((~xb) & full)) == 0)


def pattern_string(j, nn):
    """pattern index -> its '*01' string (digit at 3^k = string position k)."""
    out = []
    for k in range(nn):
        d = (j // POW3[k]) % 3
        out.append('0' if d == 0 else ('1' if d == 1 else '*'))
    return ''.join(out)


def pat_index(p):
    """'*01' string -> pattern index (the exact inverse of pattern_string)."""
    j = 0
    for k, c in enumerate(p):
        j += (0 if c == '0' else (1 if c == '1' else 2)) * POW3[k]
    return j


# ---------- n=14 globals: the masks, a bounded per-point covers-flag cache ----------
_t0 = _t.perf_counter()
Z, O = build_masks(N)
T_MASKS = _t.perf_counter() - _t0

_FLAG_CACHE = {}


def covers_flags(x):
    f = _FLAG_CACHE.get(x)
    if f is None:
        f = vec_covers_flags(Z, O, N, x)
        if len(_FLAG_CACHE) >= 32:      # THE RUN-469 MEMORY PATCH: 64 -> 32 (306 MB -> 153 MB bound)
            _FLAG_CACHE.clear()
        _FLAG_CACHE[x] = f
    return f


def covers_column_packed(x):
    """one covers-column, bit-packed over the pattern axis: 4,782,969 bits -> 598 KB."""
    return np.packbits(covers_flags(x).view(np.uint8))


def admissible_mask(off_pts):
    """the vectorized admissible-patterns filter: adm[j] = the pattern j is consistent with NO
    off point, i.e. it covers none of them (one sweep per off point, ANDed)."""
    adm = np.ones(N_PAT, dtype=bool)
    for o in off_pts:
        adm &= ~covers_flags(o)
    return adm


def build_covers_matrix(Zm, Om, nn, points, adm=None, chunk=8, flags_of=None):
    """The VECTORIZED covers-matrix: rows = all 3^nn patterns, cols = the given points,
    0/1 CSR. Built in point-chunks by numpy bit-ops; each chunk lives as a bit-packed uint8
    block ((3^nn)/8 x chunk) and is unpacked only while its flatnonzero indices are taken.
    The full patterns x 2^14 matrix would be 78 GB dense (9.8 GB bit-packed), so only the
    requested columns (the ON/OFF sets, at most a few hundred) are ever materialized."""
    if flags_of is None:
        flags_of = lambda x: vec_covers_flags(Zm, Om, nn, x)
    ncol = len(points)
    rows_parts, cols_parts = [], []
    for c0 in range(0, ncol, chunk):
        blk = np.stack([np.packbits(flags_of(x).view(np.uint8))
                        for x in points[c0:c0 + chunk]], axis=1)
        bits = np.unpackbits(blk, axis=0, count=3 ** nn).astype(bool)   # the transient chunk
        if adm is not None:
            bits &= adm[:, None]
        for j in range(bits.shape[1]):
            idx = np.flatnonzero(bits[:, j])
            rows_parts.append(idx)
            cols_parts.append(np.full(idx.size, c0 + j, dtype=np.int64))
    if rows_parts:
        rows = np.concatenate(rows_parts)
        cols = np.concatenate(cols_parts)
        data = np.ones(rows.size, dtype=np.float64)
    else:
        rows = np.zeros(0, dtype=np.int64)
        cols = np.zeros(0, dtype=np.int64)
        data = np.zeros(0)
    return sp.csr_matrix((data, (rows, cols)), shape=(3 ** nn, ncol))


def _prune_zero_rows(A):
    """drop the all-zero rows of a CSR (an exact reduction: 0 <= 1 is no constraint)."""
    live = np.diff(A.indptr) > 0
    if live.all():
        return A
    return A[live]


# ---------- the exact n12 LP/MILP interface, now over the vectorized pattern-indices ----------
def packing_lp(on_pts, off_pts):
    """(nu*, w) via linprog: maximize sum of the weights subject to every admissible pattern's
    covered-weight sum <= 1. Rows are pruned to the patterns covering >= 1 ON point
    (<= k x 2^14 rows: each ON point is covered by exactly 2^14 of the 3^14 patterns)."""
    k = len(on_pts)
    if k == 0:
        return 0.0, {}
    adm = admissible_mask(off_pts)
    # THE RUN-530/534 OOM GUARD EXTENSION: packing_lp's own build is guarded too
    # (run 534's deaths were HERE - the unpackbits 328 MiB chunk and HiGHS's
    # std::bad_alloc, unguarded while a sibling lean compile held ~39 GB).
    A, _keep_unused = _build_covers_with_retry(on_pts, adm)
    A = _prune_zero_rows(A)
    last = None
    for attempt in range(3):          # HiGHS allocates internally: retry on bad_alloc
        _oom_wait()
        try:
            res = linprog(c=-np.ones(k), A_ub=A, b_ub=np.ones(A.shape[0]),
                          bounds=[(0, None)] * k, method='highs')
            break
        except MemoryError as e:
            last = e
            gc.collect()
            print("OOM-GUARD: MemoryError in linprog attempt %d - gc + 60s + retry"
                  % (attempt + 1), flush=True)
            _t.sleep(60)
    else:
        raise last
    if not res.success or res.x is None:
        return None, {}
    w = {x: float(res.x[i]) for i, x in enumerate(on_pts)}
    return -float(res.fun), w


def greedy_cover_live(A, s):
    """THE GREEDY-FIRST ACCELERATOR (run 469, s2_sweep's validated pattern): the errs step
    needs A VALID s-cover, NOT the minimal one. A is the on-points x live-patterns CSR;
    per iteration pick the live pattern covering the most uncovered ON points (~ms each,
    vectorized column sums). Returns the chosen live-pattern indices, or None when the
    greedy exceeds s - the MILP then decides (its None is the exact no-s-cover certificate
    -> the WITNESS verdict, semantics unchanged)."""
    rem = np.ones(A.shape[0], dtype=bool)       # the uncovered ON points
    chosen = []
    A_c = A.tocsr()
    while rem.any():
        if len(chosen) >= s:
            return None                          # the greedy failed -> the exact MILP runs
        cnt = np.asarray(A_c[rem, :].sum(axis=0)).ravel()   # coverage per live pattern
        best = int(np.argmax(cnt))
        if cnt[best] == 0:
            return None                          # unreachable for live patterns, kept for safety
        chosen.append(best)
        rem &= np.asarray(A_c[:, best].toarray()).ravel() == 0
    return chosen


# THE RUN-529 OOM GUARD (landed in the MASTER at run 535: the patch surface is
# the decode-root master - build_repo re-copies runs/ from here on every publish;
# the repo-copy patches were being wiped at every stamp, the sync-hazard's
# mechanism now solved). The deep rungs' matrix builds (3^N rows) transiently
# need ~2+ GB; concurrent deep builds pushed free RAM to near zero and every
# child died (run 529's _ArrayMemoryError). The guard: (a) before the build,
# if free RAM < OOM_FLOOR_GB, wait; (b) the build + keep-scan wrapped in a
# retry-on-MemoryError loop with gc + sleep between attempts.
_OOM_FLOOR_GB = 4.0

def _free_ram_gb():
    try:
        import psutil
        return psutil.virtual_memory().available / (1024 ** 3)
    except Exception:
        try:
            import ctypes
            class _MS(ctypes.Structure):
                _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                            ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                            ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                            ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                            ("ullAvailExtendedVirtual", ctypes.c_ulonglong)]
            ms = _MS(); ms.dwLength = ctypes.sizeof(_MS)
            ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(ms))
            return ms.ullAvailPhys / (1024 ** 3)
        except Exception:
            return 64.0          # unknown: do not block

def _oom_wait():
    waits = 0
    while _free_ram_gb() < _OOM_FLOOR_GB and waits < 40:
        print("OOM-GUARD: free %.1f GB < floor %.1f GB - waiting (attempt %d)"
              % (_free_ram_gb(), _OOM_FLOOR_GB, waits + 1), flush=True)
        _t.sleep(30)
        waits += 1

def _build_covers_with_retry(on_pts, adm):
    last = None
    for attempt in range(4):
        _oom_wait()
        try:
            A_full = build_covers_matrix(Z, O, N, on_pts, adm=adm, flags_of=covers_flags)
            keep = np.asarray(A_full.sum(axis=1)).ravel() > 0
            return A_full, keep
        except MemoryError as e:      # numpy's _ArrayMemoryError subclasses MemoryError
            last = e
            gc.collect()
            print("OOM-GUARD: MemoryError on build attempt %d - gc + 60s + retry"
                  % (attempt + 1), flush=True)
            _t.sleep(60)
    raise last

def integer_cover(on_pts, off_pts, s):
    """a minimum integer cover of the ON points by admissible patterns, via milp over the
    sparse incidence (the s argument is kept for interface parity with rung_n12_par.py).
    Columns are pruned to the patterns covering >= 1 ON point (exact: a zero column of the
    constraint matrix has objective cost 1 and no constraint benefit, so no optimal min-cover
    uses it - the same cut HiGHS presolve makes).
    GREEDY-FIRST (run 469): the greedy s-cover is tried FIRST (a valid s-cover suffices for
    the errs step; the recorded cover may be non-minimal - the errs-set depends on the
    cover's PREDICTION, not its minimality); the MILP runs only when the greedy fails.
    Returns (cover, cause): cause is 'greedy(<=s)', 'milp-min' or 'gap-case' (the cover-
    cause logger's tag: 'gap-case' = the MILP certified no integer s-cover while the LP's
    nu* <= s - the fractional-window step the logger watches for)."""
    k = len(on_pts)
    adm = admissible_mask(off_pts)
    A_full, keep = _build_covers_with_retry(on_pts, adm)   # THE RUN-529 GUARD (the run-530 body edit, restored in the master at run 537)
    pat_idx = np.flatnonzero(keep)
    A = A_full[keep].tocsc().T.tocsr()          # on-points x live-patterns (the n12 form)
    m = A.shape[1]
    # THE GREEDY-FIRST ACCELERATOR: the greedy first, the exact MILP only on failure.
    g = greedy_cover_live(A, s)
    if g is not None:
        return [pattern_string(int(pat_idx[j]), N) for j in g], 'greedy(<=s)'
    res = milp(c=np.ones(m),
               constraints=LinearConstraint(A, lb=np.ones(k), ub=np.full(k, np.inf)),
               integrality=np.ones(m), bounds=Bounds(0, 1))
    if res.success:
        return [pattern_string(int(pat_idx[j]), N) for j in range(m) if res.x[j] > 0.5], 'milp-min'
    return None, 'gap-case'


# ---------- the errs-scan, vectorized over all 2^14 inputs ----------
XB_ALL = np.zeros(N_IN, dtype=np.uint32)
_ii = np.arange(N_IN, dtype=np.uint32)
for _k in range(N):
    XB_ALL |= (((_ii >> np.uint32(N - 1 - _k)) & np.uint32(1)) << np.uint32(_k))


def predict_all(cover_pats):
    """the cover's prediction over every input (bit-parallel over the 2^14 points)."""
    pred = np.zeros(N_IN, dtype=bool)
    full = np.uint32((1 << N) - 1)
    for p in cover_pats:
        j = pat_index(p)
        pred |= ((Z[j] & XB_ALL) == 0) & ((O[j] & (XB_ALL ^ full)) == 0)
    return pred


def run_s(s):
    A = []
    verdict = None
    nu_out, w_out = None, None
    causes = []          # THE COVER-CAUSE LOGGER (run 486) - marker: cover-cause
    step_times = []      # THE RUN-486 VISIBILITY PATCH: the per-step wall times (the ETA datum)
    for step in range(1200):
        gc.collect()     # THE RUN-469 MEMORY PATCH: the previous cycle's churn returned
                         # (catches the LP-cycle transients regardless of the continue paths)
        step_t0 = _t.perf_counter()
        on_pts = [x for x in A if T[x] == 1]
        off_pts = [x for x in A if T[x] == 0]
        if not on_pts:
            errs = [inputs[i] for i in np.flatnonzero(Tarr == 1)]
            A.append(errs[0])
            print(f"s={s} step={step}: PHASE seed - A {len(A)}, "
                  f"{_t.perf_counter() - step_t0:.1f}s", flush=True)   # VISIBILITY
            continue
        nu, w = packing_lp(on_pts, off_pts)
        if nu is not None and nu > s:
            verdict = f'WITNESS (nu* = {round(nu, 3)} > {s})'
            nu_out, w_out = nu, w
            print(f"s={s} step={step}: PHASE witness-lp - A {len(A)} (ON {len(on_pts)}), "
                  f"{_t.perf_counter() - step_t0:.1f}s", flush=True)   # VISIBILITY
            break
        cover, cause = integer_cover(on_pts, off_pts, s)
        causes.append(cause)
        if cover is None:
            verdict = 'WITNESS (no integer s-cover)'
            print(f"s={s} step={step}: PHASE cover -> gap-case - A {len(A)} (ON {len(on_pts)}), "
                  f"{_t.perf_counter() - step_t0:.1f}s (the MILP certified no s-cover while "
                  f"nu* <= s: the fractional-window step)", flush=True)   # VISIBILITY + CAUSE
            break
        errs = [inputs[i] for i in np.flatnonzero(predict_all(cover) != (Tarr == 1))]
        if not errs:
            verdict = 'COLLAPSE'
            print(f"s={s}: COLLAPSE - the full-correct {s}-term DNF: {cover}", flush=True)
            break
        A.append(errs[0])
        _dt = _t.perf_counter() - step_t0
        step_times.append(_dt)
        print(f"s={s} step={step}: PHASE grow ({cause}) - A {len(A)} (ON {len(on_pts)}, "
              f"OFF {len(off_pts)}), errs {len(errs)}, {_dt:.1f}s", flush=True)   # VISIBILITY
        if step % 10 == 9 and step_times:
            _avg = sum(step_times[-10:]) / len(step_times[-10:])
            print(f"s={s}: projected remaining ~{_avg * (1200 - step - 1) / 60:.1f} min at "
                  f"the last-10 average {_avg:.1f}s/step", flush=True)          # VISIBILITY
    on_pts = [x for x in A if T[x] == 1]
    off_pts = [x for x in A if T[x] == 0]
    sep = [x for x in on_pts if w_out and w_out.get(x, 0) > 0.4]
    r = {'s': s, 'verdict': verdict, 'A': A, 'nu': nu_out, 'w': w_out,
         'on': len(on_pts), 'off': len(off_pts), 'sep': sep,
         'cover_causes': causes, 'step_times_s': [round(t, 2) for t in step_times]}
    with open(OUTPATH, 'a', encoding='utf-8') as f:
        f.write(_json.dumps(r) + '\n')
    print(f"s={s}: {verdict} | A size {len(A)} (ON {len(on_pts)}, OFF {len(off_pts)})", flush=True)
    if sep:
        print(f"   non-zero-weight points ({len(sep)}): {sep}", flush=True)
    cur, peak = rss_mb()
    print(f"   [memory] RSS {cur:.0f} MB, peak {peak:.0f} MB", flush=True)
    return r


# ---------- memory profile (Windows psapi; resource fallback elsewhere) ----------
def rss_mb():
    """(current working set, peak working set) in MB."""
    try:
        import ctypes
        from ctypes import wintypes

        class _PMC(ctypes.Structure):
            _fields_ = [('cb', wintypes.DWORD), ('PageFaultCount', wintypes.DWORD),
                        ('PeakWorkingSetSize', ctypes.c_size_t), ('WorkingSetSize', ctypes.c_size_t),
                        ('QuotaPeakPagedPoolUsage', ctypes.c_size_t),
                        ('QuotaPagedPoolUsage', ctypes.c_size_t),
                        ('QuotaPeakNonPagedPoolUsage', ctypes.c_size_t),
                        ('QuotaNonPagedPoolUsage', ctypes.c_size_t),
                        ('PagefileUsage', ctypes.c_size_t), ('PeakPagefileUsage', ctypes.c_size_t)]
        pmc = _PMC()
        pmc.cb = ctypes.sizeof(_PMC)
        k32 = ctypes.windll.kernel32
        k32.GetCurrentProcess.restype = wintypes.HANDLE
        fn = ctypes.windll.psapi.GetProcessMemoryInfo
        fn.argtypes = [wintypes.HANDLE, ctypes.POINTER(_PMC), wintypes.DWORD]
        fn.restype = wintypes.BOOL
        if fn(k32.GetCurrentProcess(), ctypes.byref(pmc), ctypes.sizeof(_PMC)):
            return pmc.WorkingSetSize / (1024 * 1024), pmc.PeakWorkingSetSize / (1024 * 1024)
    except Exception:
        pass
    try:
        import resource
        ru = resource.getrusage(resource.RUSAGE_SELF)
        return ru.ru_maxrss / 1024, ru.ru_maxrss / 1024
    except Exception:
        return 0.0, 0.0


# ---------- the vectorized-vs-scalar cross-check, run at n=12 BEFORE n=14 is trusted ----------
def crosscheck(samples=100000, mat_points=4, mat_entries=10000, seed=977):
    """the vectorized covers semantics against the SCALAR covers() of the toy head:
    random (pattern, point) pairs at n=12, the index<->string roundtrip, and the
    packed-chunked covers-matrix. Zero mismatches required."""
    rng = _random.Random(seed)
    Zc, Oc = build_masks(12)
    full12 = (1 << 12) - 1
    mism = 0
    for _ in range(samples):
        j = rng.randrange(3 ** 12)
        x = format(rng.randrange(1 << 12), '012b')
        xb = xmask(x, 12)
        v = bool(((Zc[j] & np.uint32(xb)) == 0) and ((Oc[j] & np.uint32((~xb) & full12)) == 0))
        if v != bool(covers(pattern_string(j, 12), x)):
            mism += 1
    rt = 0
    for _ in range(10000):
        j = rng.randrange(3 ** 12)
        if pat_index(pattern_string(j, 12)) != j:
            rt += 1
    pts = [format(rng.randrange(1 << 12), '012b') for _ in range(mat_points)]
    M = build_covers_matrix(Zc, Oc, 12, pts)
    mm = 0
    for _ in range(mat_entries):
        r_, c_ = rng.randrange(3 ** 12), rng.randrange(mat_points)
        if int(M[r_, c_]) != int(covers(pattern_string(r_, 12), pts[c_])):
            mm += 1
    ok = (mism == 0 and rt == 0 and mm == 0)
    print(f"CROSSCHECK n=12: {samples} (pattern,point) pairs vs scalar covers: {mism} mismatches | "
          f"index<->string roundtrip: {rt} | {mat_entries} packed-matrix entries: {mm} mismatches "
          f"-> {'OK' if ok else 'FAILED'}", flush=True)
    if not ok:
        _sys.exit(1)
    return ok


if __name__ == '__main__':
    S0 = int(_sys.argv[1]) if len(_sys.argv) > 1 else 1
    S1 = int(_sys.argv[2]) if len(_sys.argv) > 2 else 13
    W = int(_sys.argv[3]) if len(_sys.argv) > 3 else 4

    # the vectorized-build profile: one covers-column sweep + a 4-point chunked matrix at n=14
    _t0 = _t.perf_counter()
    _f = vec_covers_flags(Z, O, N, inputs[N_IN // 2])
    _col_ms = (_t.perf_counter() - _t0) * 1000.0
    _t0 = _t.perf_counter()
    _M0 = build_covers_matrix(Z, O, N, inputs[:4])
    _mat_s = _t.perf_counter() - _t0
    del _M0, _f
    _cur, _peak = rss_mb()
    print(f"VECTOR BUILD n={N}: {N_PAT:,} patterns -> two uint32 bitmasks (Z, O) in {T_MASKS:.2f}s | "
          f"covers-column sweep {_col_ms:.1f} ms | 4-point chunked incidence {_mat_s:.2f}s | "
          f"RSS {_cur:.0f} MB, PEAK {_peak:.0f} MB", flush=True)

    if os.environ.get('RUNG_N14_NOCHECK') != '1':
        crosscheck()
    if S1 - S0 == 1:
        run_s(S0)
    else:
        print(f'THE PARALLEL SWEEP: s = {S0}..{S1 - 1}, {W} concurrent workers', flush=True)
        pending = list(range(S0, S1))
        running = []
        env = dict(os.environ)
        env['RUNG_N14_NOCHECK'] = '1'
        while pending or running:
            while pending and len(running) < W:
                k = pending.pop(0)
                # THE RUN-322 FIX: the children MUST receive NPAR (they defaulted
                # to 14 - the n=16 probe's launch computed n=14 rungs silently).
                p = subprocess.Popen([_sys.executable, os.path.abspath(_sys.argv[0]),
                                      str(k), str(k + 1), '1', str(NPAR)], env=env)
                running.append((k, p))
            still = []
            for k, p in running:
                if p.poll() is None:
                    still.append((k, p))
                elif p.returncode != 0:
                    print(f's={k}: EXITED {p.returncode}', flush=True)
            running = still
            if pending or running:
                _t.sleep(5)
        print('SWEEP COMPLETE', flush=True)

# THE RUN-266 NOTE: the n-parameterized form. The n=16 launch command:
#   python rung_npar.py 1 25 5 16
# (the s=1..24 range, 5 workers, n=16: 43M patterns ~350MB masks - feasible).
# The memory-scaling: the pattern-space 3^n; the n=16 masks ~350MB, the n=18 ~3GB,
# the n=20 ~28GB (the borderline). The depth-law's n=16 prediction: the wrapper-depth
# ~3, the island ~s=16-24.
