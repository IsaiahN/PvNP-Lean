"""THE n=16 RUNG-COST PROBE (the diagnostic instrument for the victory-lap ETA).

Runs ONE n=16 rung END-TO-END at s=24 -- the sweep's LAST rung, deliberately NOT duplicating
the in-flight children at s=16/17/18 -- mirroring run_s EXACTLY (the same greedy/LP loop, the
same 1200-step cap, the same LP/MILP machinery imported from rung_npar), but with PER-STEP
PROGRESS PRINTS, because the sweep's children print nothing until resolution and we cannot
see where 256+ CPU-minutes are going.

Per step it prints (flushed immediately):
  - the step index, the A-size (ON/OFF), the step's wall time;
  - the per-phase split of THAT step: admissible-mask build / incidence-matrix build /
    LP solve / cover-MILP solve / errs prediction -- via timing wrappers around the
    rung_npar functions, so the loop body is byte-identical in behavior;
  - every 10 steps: the projected total (steps x per-step) and the RSS/peak memory.

Output: rung16_probe.log (this stdout), and on resolution the verdict row appended to
rung16_probe_results.jsonl -- its OWN outpath, NOT the sweep's record/data/rung_n16_results.jsonl.

HONESTY: this is a DIAGNOSTIC (the timing datum: which phase dominates, how step time grows
with A-size, whether a rung takes hours or days), not a receipt. If this s=24 rung resolves
before the sweep's children resolve s=16, that is itself a finding (rung difficulty is not
necessarily monotone in s -- the depth-law's shape again). NO P vs NP CLAIM anywhere.

Usage: python rung16_probe.py [s]   (default 24)
"""
import os
import sys
import time
import json as _json

S = int(sys.argv[1]) if len(sys.argv) > 1 else 24
NPAR = 16
os.environ.setdefault('OMP_NUM_THREADS', '1')   # single-threaded LP (the box is saturated)

# --- import the machinery EXACTLY as the sweep's children see it (argv shape [k, k+1, 1, NPAR]) ---
_argv = list(sys.argv)
sys.argv = ['rung_npar.py', str(S), str(S + 1), '1', str(NPAR)]
import rung_npar                      # exec's the toy head, builds the 43M-pattern masks, prints SAT_16
sys.argv = _argv

_t_start = time.perf_counter()


def _elapsed():
    return time.perf_counter() - _t_start


# ---------- per-phase timers (wrappers around the machinery; behavior unchanged) ----------
PH = {'admissible_mask': 0.0, 'incidence_build': 0.0, 'lp_solve': 0.0,
      'cover_milp': 0.0, 'predict_errs': 0.0}


def _wrap(name, fn):
    def f(*a, **k):
        t0 = time.perf_counter()
        r = fn(*a, **k)
        PH[name] += time.perf_counter() - t0
        return r
    return f


_orig_lp, _orig_milp = rung_npar.linprog, rung_npar.milp
rung_npar.admissible_mask = _wrap('admissible_mask', rung_npar.admissible_mask)
rung_npar.build_covers_matrix = _wrap('incidence_build', rung_npar.build_covers_matrix)
rung_npar.linprog = _wrap('lp_solve', _orig_lp)
rung_npar.milp = _wrap('cover_milp', _orig_milp)

packing_lp = rung_npar.packing_lp
integer_cover = rung_npar.integer_cover
predict_all = rung_npar.predict_all
T = rung_npar.T
inputs = rung_npar.inputs
Tarr = rung_npar.Tarr

print(f"PROBE s={S} n={NPAR}: one rung end-to-end, per-step instrumentation; "
      f"DIAGNOSTIC ONLY (timing datum, not a receipt; NO P vs NP claim). "
      f"start t={time.strftime('%Y-%m-%d %H:%M:%S')}", flush=True)


def _phases_str(pre):
    """per-phase seconds accumulated DURING the current step."""
    return {k: round(PH[k] - pre.get(k, 0.0), 2) for k in PH}


def run_s_probed(s):
    A = []
    verdict = None
    nu_out, w_out = None, None
    step_times = []
    for step in range(1200):
        pre = dict(PH)
        _st0 = time.perf_counter()
        on_pts = [x for x in A if T[x] == 1]
        off_pts = [x for x in A if T[x] == 0]

        if not on_pts:
            errs = [inputs[i] for i in np.flatnonzero(Tarr == 1)]
            A.append(errs[0])
            dt = time.perf_counter() - _st0
            step_times.append(dt)
            print(f"[step {step:04d}] A={len(A)} (ON 0, OFF {len(off_pts)}) "
                  f"| seed-step {dt:.2f}s | t+{_elapsed():.1f}s", flush=True)
            continue

        nu, w = packing_lp(on_pts, off_pts)
        _lp_done = time.perf_counter()
        if nu is not None and nu > s:
            verdict = f'WITNESS (nu* = {round(nu, 3)} > {s})'
            nu_out, w_out = nu, w
            dt = time.perf_counter() - _st0
            step_times.append(dt)
            ph = _phases_str(pre)
            print(f"[step {step:04d}] A={len(A)} (ON {len(on_pts)}, OFF {len(off_pts)}) "
                  f"| step {dt:.1f}s [adm {ph['admissible_mask']:.1f} build {ph['incidence_build']:.1f} "
                  f"LP {ph['lp_solve']:.1f}] | nu*={round(nu, 3)} > {s} -> WITNESS | t+{_elapsed():.1f}s",
                  flush=True)
            break

        cover = integer_cover(on_pts, off_pts, s)
        _milp_done = time.perf_counter()
        if cover is None:
            verdict = 'WITNESS (no integer s-cover)'
            dt = time.perf_counter() - _st0
            step_times.append(dt)
            ph = _phases_str(pre)
            print(f"[step {step:04d}] A={len(A)} (ON {len(on_pts)}, OFF {len(off_pts)}) "
                  f"| step {dt:.1f}s [adm {ph['admissible_mask']:.1f} build {ph['incidence_build']:.1f} "
                  f"LP {ph['lp_solve']:.1f} MILP {ph['cover_milp']:.1f}] | nu*={round(nu, 3)} | "
                  f"NO integer {s}-cover -> WITNESS | t+{_elapsed():.1f}s", flush=True)
            break

        _e0 = time.perf_counter()
        errs = [inputs[i] for i in np.flatnonzero(predict_all(cover) != (Tarr == 1))]
        PH['predict_errs'] += time.perf_counter() - _e0
        dt = time.perf_counter() - _st0
        step_times.append(dt)
        ph = _phases_str(pre)
        print(f"[step {step:04d}] A={len(A)} (ON {len(on_pts)}, OFF {len(off_pts)}) "
              f"| step {dt:.1f}s [adm {ph['admissible_mask']:.1f} build {ph['incidence_build']:.1f} "
              f"LP {ph['lp_solve']:.1f} MILP {ph['cover_milp']:.1f} errs {ph['predict_errs']:.2f}] "
              f"| nu*={round(nu, 3)} cover={len(cover)} errs={len(errs)} | t+{_elapsed():.1f}s", flush=True)

        if not errs:
            verdict = 'COLLAPSE'
            print(f"s={s}: COLLAPSE - the full-correct {s}-term DNF: {cover}", flush=True)
            break
        A.append(errs[0])

        if (step + 1) % 10 == 0:
            avg = sum(step_times) / len(step_times)
            recent = sum(step_times[-10:]) / min(10, len(step_times))
            cur, peak = rung_npar.rss_mb()
            print(f"[profile @ step {step + 1}] elapsed {_elapsed():.1f}s | avg {avg:.1f}s/step | "
                  f"last-10 {recent:.1f}s/step | projected total (steps x avg) "
                  f"~{len(step_times) * avg:.0f}s+ | phase totals {json_compact()} | "
                  f"RSS {cur:.0f} MB, peak {peak:.0f} MB", flush=True)
    else:
        verdict = 'STEP-CAP 1200'
        print(f"s={s}: hit the 1200-step cap", flush=True)

    on_pts = [x for x in A if T[x] == 1]
    off_pts = [x for x in A if T[x] == 0]
    sep = [x for x in on_pts if w_out and w_out.get(x, 0) > 0.4]
    total = _elapsed()
    r = {'s': s, 'verdict': verdict, 'A': A, 'nu': nu_out, 'w': w_out,
         'on': len(on_pts), 'off': len(off_pts), 'sep': sep,
         'probe': {'wall_s': round(total, 1), 'steps': len(step_times),
                   'phase_totals_s': {k: round(v, 1) for k, v in PH.items()},
                   'diagnostic': True,
                   'note': 'timing datum only; resolution order vs in-flight s=16/17/18 children '
                           'is itself a datum (rung difficulty may be non-monotone in s); '
                           'no P vs NP claim'}}
    with open('rung16_probe_results.jsonl', 'a', encoding='utf-8') as f:
        f.write(_json.dumps(r) + '\n')
    print(f"s={s}: {verdict} | A size {len(A)} (ON {len(on_pts)}, OFF {len(off_pts)}) "
          f"| total wall {total:.1f}s | phase totals {json_compact()}", flush=True)
    if sep:
        print(f"   non-zero-weight points ({len(sep)}): {sep}", flush=True)
    return r


def json_compact():
    return ' '.join(f"{k}={v:.1f}s" for k, v in PH.items())


import numpy as np  # noqa: E402  (the seed-step branch uses flatnonzero)

if __name__ == '__main__':
    run_s_probed(S)
    print("PROBE DONE (diagnostic run; rung-cost datum in rung16_probe.log / "
          "rung16_probe_results.jsonl)", flush=True)
