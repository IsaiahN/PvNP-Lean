"""REGION-WIDTH CALIBRATION instrument (run 252's instrument, built).

Measures how tightly the CHEAP formalizable constraint-web pins the n=12 ladder's
certificates, at the sizes where the actuals are held (the brute-provable tier,
n < 14). Monte-Carlo over single point-swap mutations of each rung's observed
certificate A (remove one point of A, insert one point of {0,1}^12 \\ A; the
entering point's class is the toy's own SAT_12 verdict):

  C1  size-in-range:      |A'| within the ladder-wide observed range of |A|.
  C2  split-in-range:     the ON and OFF counts within the ladder-wide observed
                          ranges.
  C3  nu*-track:          an inherited dual weight-vector (the observed support
                          weights, with the entering point tried at weight 0 and
                          at each weight class the rung's own dual uses, plus
                          1/2 and 1) remains FEASIBLE -- every admissible cube
                          carries weight <= 1 -- and achieves value in the
                          track set {s+1, s+0.5} (run 245/254).
                          Direction stated honestly: a passing variant CERTIFIES
                          nu*' >= track from below (an exhibited feasible vector);
                          the upper side (nu*' not exceeding the track) is NOT
                          checked -- the exact LP over ~3^12 cubes is outside
                          Monte-Carlo budget. C3 is the track-law's cheap
                          lower-certificate surrogate.
  C4  pairwise-distinct:  the mutant exhibits a pairwise non-co-coverable
                          (OFF-separated) ON family of size >= the observed
                          rung's separated core (its weight-1 points, the
                          "pairwise non-co-coverable" certificate of runs
                          190-192). Checked by core survival plus a multi-start
                          greedy packing lower bound -- cheap, conservative
                          (a lower-bound certificate on the packing number).

Feasibility of a weight-vector is checked EXACTLY, not approximately: for
weights from a finite class set, w is feasible iff every MINIMAL weight-subset S
of the support with sum(w(S)) > 1 has its tightest cube merge(S) covering an OFF
point (any violating cube contains the tightest cube of a violating subset;
minimal violating subsets have size <= 2/w_min, here <= 6, and are enumerated
exhaustively per rung). This is the pairwise-distinctness condition generalized
to fractional weights (halves and thirds both occur in the record).

HONEST LIMITATION (also stamped in the output): this calibrates the
CHEAP-constraint-web's pin -- the four formalizable filters above -- NOT the
full theorem-web. The satellite theorems (sphere-covering volume bounds,
inapproximability, duality structure, circuit hierarchies, run 253's census)
are not yet compiled as filters; the shape-catalog per rung
(record/data/shape_catalog_results.jsonl) is future filter material. The
metric's purpose is the calibration-methodology demonstration; the full web's
pin-power is the follow-up. A second honest reading: the web's pin is on the
VERDICT, and the certificate A need not be unique -- a substantial width may
reflect genuine certificate-degeneracy (many valid A's) as well as web
weakness; the "invisible swap" diagnostic separates the two.

Output: record/data/region_width_n12.json + printed summary.
No other file is modified. Pure stdlib + numpy.
"""
import contextlib
import io
import itertools
import json
import math
import sys
import time
from collections import Counter
from pathlib import Path

import numpy as np

N = 16
MASK = (1 << N) - 1
SEED = 2542026
EPS = 1e-9
DATA = Path('record/data')
OUT = DATA / 'region_width_n16_v2_filters.json'
N_MUT = int(sys.argv[1]) if len(sys.argv) > 1 else 20000   # mutants per rung

LIMITATION = (
    "This measures the CHEAP-constraint-web's pin (C1 size-range, C2 split-range, "
    "C3 nu*-track lower-certificate, C4 pairwise-distinctness), NOT the full "
    "theorem-web: the satellite theorems of the corral-and-triangulate ensemble "
    "(run 251-253) are not yet compiled as filters, and C3 checks only the lower "
    "side of the track law (an exhibited feasible weight-vector on {s+1, s+0.5}); "
    "the exact LP nu* is outside Monte-Carlo budget. The full web's pin-power is "
    "the follow-up; this run demonstrates the calibration methodology."
)

# ---------------------------------------------------------------- the toy ----
# T-table over all 2^12 inputs, from the unmodified head of run177_toy_witness.py
# (the same instantiation rung_n12.py used, so classifications match the record).
_src = Path('run177_toy_witness.py').read_text(encoding='utf-8')
_head = _src.split('say("TOY INSTANTIATION')[0]
_ns = {}
with contextlib.redirect_stdout(io.StringIO()):
    exec(_head, _ns)
parse_prefix, satisfiable = _ns['parse_prefix'], _ns['satisfiable']

T = np.zeros(1 << N, dtype=np.int64)
for i in range(1 << N):
    t = parse_prefix(format(i, f'0{N}b'))
    T[i] = (1 if satisfiable(t) else 0) if t is not None else 0
TOT_ON = int(T.sum())


def snap(w):
    """Snap a recorded weight to the exact rational class it came from
    (halves or thirds; the record stores 3-decimal floats)."""
    best, bw = None, None
    for denom in (2, 3, 4, 6):
        for k in range(denom + 1):
            v = k / denom
            d = abs(w - v)
            if d < 1e-3 and (best is None or d < best):
                best, bw = d, v
    if bw is None:
        raise ValueError(f'unsnappable weight {w!r}')
    return bw


def covers_mask(f1, f0, pts):
    """Do the tightest cubes (fixed-1 mask f1, fixed-0 mask f0) cover the points?
    Returns bool matrix [cube, point]."""
    f1 = np.asarray(f1, dtype=np.int64).reshape(-1)
    f0 = np.asarray(f0, dtype=np.int64).reshape(-1)
    pts = np.asarray(pts, dtype=np.int64).reshape(-1)
    if f1.size == 0 or pts.size == 0:
        return np.zeros((f1.size, pts.size), dtype=bool)
    return ((pts[None, :] & f1[:, None]) == f1[:, None]) & \
           ((pts[None, :] & f0[:, None]) == 0)


def minimal_combos(avail):
    """avail: sorted list of (wval, count). All MINIMAL multisets with sum > 1
    (every single-element removal drops the sum to <= 1). Exactness: w is
    feasible iff no minimal subset of the support with weight-sum > 1 has an
    OFF-free tightest cube; minimal violators have size k <= 2/w_min."""
    wmin = min(w for w, c in avail if c > 0)
    maxk = int(math.ceil(2.0 / wmin))
    out = []

    def dfs(idx, counts, ssum, size):
        if ssum > 1.0 + EPS:
            if all(ssum - w <= 1.0 + EPS for w in counts):
                out.append(dict(counts))
            return
        if idx >= len(avail) or size >= maxk:
            return
        w, cnt = avail[idx]
        for take in range(min(cnt, maxk - size) + 1):
            if take:
                counts[w] = take
            dfs(idx + 1, counts, ssum + take * w, size + take)
            if take:
                del counts[w]

    dfs(0, {}, 0.0, 0)
    return out


def instantiate(combo, pools, forced_class=None, forced_idx=None):
    """Expand a minimal combo into concrete support-index tuples.
    pools: {wval: [local indices]}. forced_class/forced_idx: one element that
    must appear in its class's selection."""
    classes = [w for w in sorted(combo) if combo[w] > 0]
    per_class = []
    for w in classes:
        c = combo[w]
        pool = pools.get(w)
        if pool is None or len(pool) < c:
            return
        if w == forced_class:
            rest = [i for i in pool if i != forced_idx]
            if len(rest) < c - 1:
                return
            per_class.append([(forced_idx,) + t
                              for t in itertools.combinations(rest, c - 1)])
        else:
            per_class.append(list(itertools.combinations(pool, c)))
    for pick in itertools.product(*per_class):
        yield tuple(x for t in pick for x in t)


def near_track(x, s):
    return abs(x - (s + 1.0)) < 1e-6 or abs(x - (s + 0.5)) < 1e-6


# ------------------------------------------------------------- per-rung ------
class RungCal:
    def __init__(self, d):
        self.s = int(d['s'])
        self.nu = float(d['nu'])          # the record's nu* (exact on the track)
        self.A = [int(x, 2) for x in d['A']]
        assert len(set(self.A)) == len(self.A), 'duplicate points in A'
        wd = d.get('w') or {}
        assert wd, 'rung without a dual weight vector'
        assert len(wd) == d['on'] and len(self.A) - len(wd) == d['off']
        self.wmap = {int(k, 2): snap(float(v)) for k, v in wd.items()}
        assert set(self.wmap) <= set(self.A)
        self.on_set = set(self.wmap)
        self.off_pts = [p for p in self.A if p not in self.on_set]
        assert all(T[p] == 1 for p in self.wmap), 'toy/record ON mismatch'
        assert all(T[p] == 0 for p in self.off_pts), 'toy/record OFF mismatch'
        self.on = np.array(sorted(self.on_set), dtype=np.int64)
        self.off = np.array(self.off_pts, dtype=np.int64)
        wsum = sum(self.wmap.values())
        assert abs(wsum - self.nu) < 1e-6, \
            f'rung {self.s}: weight sum {wsum} != nu {self.nu}'
        self.size = len(self.A)
        self.comp = np.array(sorted(set(range(1 << N)) - set(self.A)),
                             dtype=np.int64)
        # the support: positive-weight ON points; the core: weight-1 points
        supp = sorted(p for p, w in self.wmap.items() if w > EPS)
        self.supp = np.array(supp, dtype=np.int64)
        self.sw = np.array([self.wmap[p] for p in supp], dtype=np.float64)
        self.supp_ix = {p: i for i, p in enumerate(supp)}
        self.c1 = int((self.sw > 1 - EPS).sum())
        self.core = self.supp[self.sw > 1 - EPS]
        self.codes = np.rint(self.sw * 12).astype(np.int64)   # w*12: exact codes (2,3,4,6)
        # ---- static exact-feasibility machinery for the OBSERVED support ----
        cnt = Counter(self.codes.tolist())
        self.avail0 = sorted((c / 12.0, n) for c, n in cnt.items())
        self.wmin = min(w for w, _ in self.avail0)
        self.combos0 = minimal_combos(self.avail0)
        pools0 = {}
        for i, c in enumerate(self.codes):
            pools0.setdefault(c / 12.0, []).append(i)
        F1, F0, MEM, COV = [], [], [], []
        for combo in self.combos0:
            insts = list(instantiate(combo, pools0))
            if not insts:
                continue
            pts = self.supp[np.array(insts, dtype=np.int64)]
            f1 = np.bitwise_and.reduce(pts, axis=1)
            f0 = np.bitwise_and.reduce((~pts) & MASK, axis=1)
            cov = covers_mask(f1, f0, self.off).sum(axis=1).astype(np.int32)
            mem = np.zeros((len(insts), len(supp)), dtype=bool)
            for r, inst in enumerate(insts):
                mem[r, list(inst)] = True
            F1.append(f1)
            F0.append(f0)
            MEM.append(mem)
            COV.append(cov)
        self.f1 = np.concatenate(F1)
        self.f0 = np.concatenate(F0)
        self.mem = np.concatenate(MEM)
        self.cov0 = np.concatenate(COV)
        self.all_keep = np.ones(self.f1.size, dtype=bool)
        # CALIBRATION SELF-TEST: the observed dual vector must be feasible.
        assert not (self.cov0 == 0).any(), \
            f'rung {self.s}: observed dual fails the exact feasibility check'

    # -- exact feasibility of the inherited support under the mutant's OFF' --
    def feas_static(self, r_pt, q_pt, r_on, q_off):
        li = self.supp_ix.get(r_pt, -1) if r_on else -1
        keep = self.all_keep if li < 0 else ~self.mem[:, li]
        if not keep.any():
            return False
        f1k = self.f1[keep]
        f0k = self.f0[keep]
        cov = self.cov0[keep].copy()
        if not r_on:                      # r was OFF and left the OFF set
            cov -= covers_mask(f1k, f0k, [r_pt]).sum(axis=1)
        if q_off:                         # q entered the OFF set
            cov += covers_mask(f1k, f0k, [q_pt]).sum(axis=1)
        return not (cov == 0).any()

    # -- minimal combos that CONTAIN the entering point q at weight wq --
    def q_merges_ok(self, q_pt, wq, r_pt, r_on, off_prime):
        li = self.supp_ix.get(r_pt, -1) if r_on else -1
        keep_s = np.ones(self.supp.size, dtype=bool)
        if li >= 0:
            keep_s[li] = False
        rem = self.supp[keep_s]
        rem_codes = self.codes[keep_s]
        wqc = int(round(wq * 12))
        comb = np.append(rem, q_pt)
        qi = rem.size
        cnt = Counter(rem_codes.tolist())
        cnt[wqc] += 1
        avail = sorted((c / 6.0, n) for c, n in cnt.items())
        pools = {}
        for i, c in enumerate(rem_codes):
            pools.setdefault(c / 6.0, []).append(i)
        pools.setdefault(wqc / 6.0, []).append(qi)
        wfq = wqc / 12.0
        for combo in minimal_combos(avail):
            if combo.get(wfq, 0) < 1:
                continue
            insts = [inst for inst in instantiate(combo, pools,
                                                  forced_class=wfq,
                                                  forced_idx=qi)]
            if not insts:
                continue
            pts = comb[np.array(insts, dtype=np.int64)]
            f1 = np.bitwise_and.reduce(pts, axis=1)
            f0 = np.bitwise_and.reduce((~pts) & MASK, axis=1)
            if (covers_mask(f1, f0, off_prime).sum(axis=1) == 0).any():
                return False
        return True

    # -- C4 fallback: greedy packing lower bound on the co-coverability graph --
    def greedy_packing(self, on_pts, off_pts, rng, restarts=12, need=None):
        nd = self.c1 if need is None else need
        k = int(on_pts.size)
        if k < nd:
            return 0
        iu0, iu1 = np.triu_indices(k, 1)
        f1 = on_pts[iu0] & on_pts[iu1]
        f0 = (~on_pts[iu0] & ~on_pts[iu1]) & MASK
        conf = covers_mask(f1, f0, off_pts).sum(axis=1) > 0
        adj = np.zeros((k, k), dtype=bool)
        adj[iu0, iu1] = conf
        adj |= adj.T
        best = 1 if k else 0
        for _ in range(restarts):
            order = rng.permutation(k)
            members = np.zeros(k, dtype=bool)
            cnt = 0
            for v in order:
                sel = np.flatnonzero(members)
                if sel.size == 0 or adj[v, sel].all():
                    members[v] = True
                    cnt += 1
                    if cnt >= nd:
                        return cnt          # early exit: requirement met
            best = max(best, cnt)
        return best

    # ------------------------------------------------ the Monte-Carlo ----
    def run_mc(self, n_mut, ranges, seed):
        rng = np.random.default_rng(seed)
        variants = sorted({0.5, 1.0} | {float(c) / 6.0
                                        for c in np.unique(self.codes)})
        st = Counter()
        stv = Counter()          # passes among web-VISIBLE mutants only
        inv = 0
        for _ in range(n_mut):
            r_pt = int(self.A[rng.integers(0, self.size)])
            q_pt = int(self.comp[rng.integers(0, self.comp.size)])
            r_on = r_pt in self.on_set
            w_r = self.wmap.get(r_pt, 0.0)
            q_on = bool(T[q_pt] == 1)
            q_off = not q_on
            # the mutant's ON'/OFF'
            if r_on:
                onp = self.on[self.on != r_pt]
                offp = self.off
            else:
                onp = self.on
                offp = self.off[self.off != r_pt]
            if q_on:
                onp = np.append(onp, q_pt)
            else:
                offp = np.append(offp, q_pt)
            # C1: size within the ladder-wide observed range
            c1_ok = ranges['size'][0] <= self.size <= ranges['size'][1]
            # C2: the ON/OFF split within the ladder-wide observed ranges
            c2_ok = (ranges['on'][0] <= onp.size <= ranges['on'][1]
                     and ranges['off'][0] <= offp.size <= ranges['off'][1])
            # the invisible class: a zero-weight ON point replaced by an ON
            # point -- the cheap web cannot see it at all (all four filters
            # are structurally blind to it)
            if r_on and w_r <= EPS and q_on:
                inv += 1
                vis = False
            else:
                vis = True
            # C3: the inherited dual certificate on the nu*-track
            base_sum = self.nu - (w_r if r_on else 0.0)
            c3_ok = False
            if self.feas_static(r_pt, q_pt, r_on, q_off):
                if near_track(base_sum, self.s):
                    c3_ok = True
                elif q_on:
                    for wq in variants:
                        if wq <= EPS:
                            continue
                        if near_track(base_sum + wq, self.s) and \
                                self.q_merges_ok(q_pt, wq, r_pt, r_on, offp):
                            c3_ok = True
                            break
            # C4: pairwise-distinctness (the separated core survives at size)
            r_in_core = r_on and w_r > 1 - EPS
            surv = self.core[self.core != r_pt] if r_in_core else self.core
            qok = False
            if q_on:
                if surv.size:
                    f1 = q_pt & surv
                    f0 = (~q_pt & ~surv) & MASK
                    qok = bool((covers_mask(f1, f0, offp).sum(axis=1) > 0).all())
                else:
                    qok = True
            size0 = int(surv.size) + (1 if qok else 0)
            if size0 >= self.c1:
                c4_ok = True
            else:
                c4_ok = self.greedy_packing(onp, offp, rng) >= self.c1
            # C5 (run 305, the tier-1 filter's printable mass form): a pairwise
            # OFF-separated ON family of size >= s+1 - the FLAT threshold
            # (F_T1_03/F_T1_05_chk), vs C4's rung-specific core threshold.
            need5 = max(self.c1, self.s + 1)
            if need5 == self.c1:
                c5_ok = c4_ok          # implied: no added power at this rung
            else:
                c5_ok = self.greedy_packing(onp, offp, rng, need=need5) >= need5
            if c5_ok:
                st['C5'] += 1
            all_ok = c1_ok and c2_ok and c3_ok and c4_ok and c5_ok
            if c1_ok:
                st['C1'] += 1
            if c2_ok:
                st['C2'] += 1
            if c3_ok:
                st['C3'] += 1
            if c4_ok:
                st['C4'] += 1
            if all_ok:
                st['ALL'] += 1
            if vis:
                if c1_ok:
                    stv['C1'] += 1
                if c2_ok:
                    stv['C2'] += 1
                if c3_ok:
                    stv['C3'] += 1
                if c4_ok:
                    stv['C4'] += 1
                if c5_ok:
                    stv['C5'] += 1
                if all_ok:
                    stv['ALL'] += 1
        return st, stv, inv


# ----------------------------------------------------------------- main ------
def main():
    t0 = time.time()
    rungs = [json.loads(line)
             for line in (DATA / 'rung_n16_results.jsonl')
             .read_text(encoding='utf-8').splitlines() if line.strip()]
    # DATA-DRIFT NOTE (run 305): the ladder has since gained rows without dual
    # weight vectors (the s>=26 sweep rows); the calibration set stays the
    # original's (the rows with 'w', s=9..25) for comparability with run 264.
    rungs = [d for d in rungs if d.get('w')]
    rungs.sort(key=lambda d: d['s'])
    cals = [RungCal(d) for d in rungs]
    # ladder-wide observed ranges (the C1/C2 range constraints)
    ranges = {
        'size': (min(c.size for c in cals), max(c.size for c in cals)),
        'on': (min(c.on.size for c in cals), max(c.on.size for c in cals)),
        'off': (min(c.off.size for c in cals), max(c.off.size for c in cals)),
    }
    print(f'SAT_{N}: {TOT_ON} ON / {(1 << N) - TOT_ON} OFF inputs; '
          f'{len(cals)} rungs s={cals[0].s}..{cals[-1].s}; '
          f'ranges size{ranges["size"]} on{ranges["on"]} off{ranges["off"]}')
    print(f'Monte-Carlo: {N_MUT} single point-swap mutants per rung, '
          f'seed {SEED}')
    per_rung = []
    for c in cals:
        track_ok = near_track(c.nu, c.s)
        st, stv, inv = c.run_mc(N_MUT, ranges, [SEED, c.s])
        width = st['ALL'] / N_MUT
        vis = N_MUT - inv
        row = {
            's': c.s,
            'nu': c.nu,
            'track_ok_on_record': bool(track_ok),
            'size': c.size,
            'on': int(c.on.size),
            'off': int(c.off.size),
            'support': int(c.supp.size),
            'core_weight1': c.c1,
            'static_merge_constraints': int(c.f1.size),
            'width_all5': width,
            'pass_C1': st['C1'] / N_MUT,
            'pass_C2': st['C2'] / N_MUT,
            'pass_C3': st['C3'] / N_MUT,
            'pass_C4': st['C4'] / N_MUT,
            'pass_C5': st['C5'] / N_MUT,
            'invisible_swaps': inv / N_MUT,
            'visible_class_width': (stv['ALL'] / vis) if vis else None,
            'visible_pass_C2': (stv['C2'] / vis) if vis else None,
            'visible_pass_C3': (stv['C3'] / vis) if vis else None,
            'visible_pass_C4': (stv['C4'] / vis) if vis else None,
            'visible_pass_C5': (stv['C5'] / vis) if vis else None,
        }
        per_rung.append(row)
        print(f'  s={c.s:2d}: width {width:.4f} '
              f'(C1 {row["pass_C1"]:.3f} C2 {row["pass_C2"]:.3f} '
              f'C3 {row["pass_C3"]:.3f} C4 {row["pass_C4"]:.3f}) '
              f'invisible {row["invisible_swaps"]:.3f} '
              f'visible-width {row["visible_class_width"]:.4f}')
    widths = [r['width_all5'] for r in per_rung]
    mean_w = sum(widths) / len(widths)
    tight = min(per_rung, key=lambda r: r['width_all5'])
    loose = max(per_rung, key=lambda r: r['width_all5'])
    mean_inv = sum(r['invisible_swaps'] for r in per_rung) / len(per_rung)
    vis_ws = [r['visible_class_width'] for r in per_rung
              if r['visible_class_width'] is not None]
    mean_vis = sum(vis_ws) / len(vis_ws)
    out = {
        'instrument': 'region-width calibration v2 at n=16 (run 317), cheap-web + C5 - the P-1 pre-registered test (the hit-zone ~s=16-24, the alternation included)'
        'n': N,
        'data_source': 'record/data/rung_n16_results.jsonl '
                       '(the n=12 ladder, rungs s=9..25)',
        'n_mutants_per_rung': N_MUT,
        'seed': SEED,
        'mutation_class': 'single point-swap: remove one point of A, insert '
                          'one point of {0,1}^12 \\ A (entering point class = '
                          "the toy's SAT_12 verdict)",
        'constraints': {
            'C1': "|A'| within the ladder-wide observed range of |A|",
            'C2': 'ON and OFF counts within the ladder-wide observed ranges',
            'C3': 'an inherited dual weight-vector (observed support weights; '
                  'entering point tried at 0 and at each weight class the '
                  'rung uses, plus 1/2 and 1) stays feasible (every '
                  'admissible cube carries weight <= 1, checked EXACTLY via '
                  'minimal weight-subsets, size <= 2/w_min) with value in '
                  '{s+1, s+0.5}; lower-certificate surrogate for the exact LP',
            'C4': 'a pairwise non-co-coverable (OFF-separated) ON family of '
                  'size >= the observed rung weight-1 core; core survival + '
                  'multi-start greedy packing lower bound (conservative)',
        },
        'limitation': LIMITATION,
        'per_rung': per_rung,
        'aggregate': {
            'mean_width': mean_w,
            'tightest': {'s': tight['s'], 'width': tight['width_all5']},
            'loosest': {'s': loose['s'], 'width': loose['width_all5']},
            'mean_invisible_swap_fraction': mean_inv,
            'mean_visible_class_width': mean_vis,
        },
    }
    OUT.write_text(json.dumps(out, indent=2), encoding='utf-8')
    print()
    print('=== REGION-WIDTH CALIBRATION SUMMARY (n=12, cheap constraint-web) ===')
    print(f'  mean width            : {mean_w:.4f}  '
          f'(fraction of single-swap mutants surviving all four filters)')
    print(f'  tightest rung         : s={tight["s"]}  width '
          f'{tight["width_all5"]:.4f}')
    print(f'  loosest rung          : s={loose["s"]}  width '
          f'{loose["width_all5"]:.4f}')
    print(f'  mean invisible-swap fraction : {mean_inv:.4f}  '
          f'(zero-weight-ON -> ON swaps, structurally invisible to the web)')
    print(f'  mean visible-class width     : {mean_vis:.4f}  '
          f'(width conditioned on web-visible swaps)')
    print()
    print('LIMITATION: ' + LIMITATION)
    print(f'\nOutput written: {OUT}')
    print(f'Elapsed: {time.time() - t0:.1f}s')


if __name__ == '__main__':
    main()
