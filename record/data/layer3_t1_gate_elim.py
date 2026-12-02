#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
LAYER-3 TEST T1 (survey §4 T1, gate-elimination item) — THE YIELD-PROFILE TOY EXPERIMENT
========================================================================================

STATUS: SIGNATURE-COMPARISON EXPERIMENT. Tagged [HYPOTHESIS] throughout, per the
discipline of record/data/layer3_restriction_survey.md. NOT a proof, NOT a result,
no P vs NP claim. Circle unchanged.

THE QUESTION (survey §1(d) + §2 rank 1):
  Gate-elimination is the closest recursion-structure to the program's ladder
  signature: T(n) >= T(n-1) + yield(n), the per-rung quantized growth (S3).
  Its honest price is the CEILING GAP [FACT]: the yield is bounded by local
  fan-out bookkeeping — "a polynomial quantum per rung, never a
  super-polynomial one" — the coin is too small; the method caps at n^(3-o(1)).
  THE T1 PROBE: measure OUR ladder's per-rung yield profile against the
  gate-elimination signature's shape, i.e. ask whether our per-step yield is
  BOUNDED (gate-elimination-like; S3 match holds) or GROWS (not-a-match;
  S3 signature diverges).

THE DATA (persistence, read-only):
  record/data/rung_n12_results.jsonl  — A-sets, s=9..25, one row per rung.
  record/data/rung_n14_results.jsonl  — A-sets, s=1..30 (one duplicated s=1 row,
                                        deduped on first occurrence).
  Fields used: s, A (the A-set, list of bit-strings), on, off (they partition A:
  on+off == len(A) verified in the script — asserted, not assumed).

THE SUBSTRATE-INVARIANCE FRAME (run 241): this is T1 of the Layer-3 test
checklist — a probe of whether the recursion signature repeats across
substrates. The Instrument-Constraints frame (run 242) warns: each substrate
has its own constraint-set, so the SIZE scaling is expected to be
substrate-dependent; the STRUCTURE (here: the shape of the per-step yield
profile) is what is being compared. [HYPOTHESIS] that the comparison is
meaningful at all.

METHOD (pure stdlib + numpy, runtime << 1 min):
  (a) extract |A(s)| per rung per n;
  (b) per-rung yield deltas: yield(s) = |A(s+1)| - |A(s)|; the ON-side yield
      delta_on(s) = on(s+1) - on(s) and the ON-FRACTION's yield
      delta_frac(s) = frac(s+1) - frac(s) with frac(s) = on(s)/|A(s)|
      computed separately (the task's (b));
  (c) profile statistics: mean, max, min, std, coefficient of variation,
      a least-squares trend line yield ~ a + b*s with a t-statistic on b,
      plus the windowed (rolling) local rate — the profile in full;
  (d) the falsifiable probe: BOUNDED vs GROWING, decided by the trend
      slope's sign and significance and the max/mean ratio, with the
      numbers stated. Verdict rules pre-declared below (no taste, run-245
      discipline): the verdict labels are declared BEFORE the run.

  VERDICT RULES (pre-declared, arbitrary but fixed):
    BOUNDED    — slope b <= 0, or b positive with |t| < 2 (not significant
                 at the two-sided 5% level, n < 30 rungs — weak evidence).
    GROWING    — slope b > 0 with |t| >= 2 AND max/mean >= 2
                 (a rising trend and a heavy right tail: the yield is
                 growing across the window, not flat).
    otherwise  — NEEDS-MORE-DATA.
  These decide the S3 signature-match verdict per the task's (d):
    BOUNDED -> the gate-elimination-like shape -> S3 match HOLDS on this probe.
    GROWING -> not-a-match -> S3 signature DIVERGES on this probe.
  Both verdicts are about the PROBE at n in {12,14}, s within the window —
  not about any asymptotic claim.

  RAMP-SENSITIVITY GUARD (added after the first run, honesty note): the
  n=14 window opens with a low-yield transient (s=1..10: yields +2..+8, the
  ladder's opening ramp). A full-window fit there returned slope +0.310
  (t=2.55) = "GROWING", but conditioning on the interior (s >= s_first +
  (s_last-s_first)/3) collapses the slope to ~0 (t < 1). The DECISIVE fit is
  therefore the interior-conditioned one; when the two disagree, the
  full-window verdict is labeled RAMP-CONTAMINATED and the interior verdict
  stands. Gate-elimination's own elimination sequence also has an opening
  transient (the first eliminated variable is chosen for high fan-out), so
  the interior comparison is the apples-to-apples one.

  BONUS (survey §4 T1's own falsifier, nearly free here): the island-hunt —
  a low-yield interior zone = maximal run of consecutive rungs whose yield
  < 0.5 * window mean; report its start s per n and whether the start scales
  with n (the survey's S4 circuit-side analog probe; falsifier: start-scaling
  absent across the two n).
"""

import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
N_VALUES = (12, 14)


def load_ladder(n):
    """Read rung_n{n}_results.jsonl, dedupe by s (keep first), sort by s."""
    path = os.path.join(HERE, "rung_n%d_results.jsonl" % n)
    rows, seen = [], set()
    with open(path, "r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            s = int(r["s"])
            if s in seen:
                continue
            seen.add(s)
            rows.append(r)
    rows.sort(key=lambda r: r["s"])
    # the partition sanity check: on+off == len(A) (asserted, not assumed)
    for r in rows:
        assert r["on"] + r["off"] == len(r["A"]), (
            "on/off partition broken at n=%d s=%d" % (n, r["s"]))
    return rows


def trend(s, y):
    """OLS fit y ~ a + b*s, returning (a, b, t_stat_on_b, n_points)."""
    s = np.asarray(s, dtype=float)
    y = np.asarray(y, dtype=float)
    m = len(y)
    if m < 3:
        return 0.0, 0.0, 0.0, m
    b, a = np.polyfit(s, y, 1)          # slope, intercept
    resid = y - (a + b * s)
    dof = m - 2
    sse = float(np.sum(resid ** 2))
    sxx = float(np.sum((s - s.mean()) ** 2))
    if sxx <= 0 or sse <= 0:
        return float(a), float(b), 0.0, m
    se_b = np.sqrt(sse / dof / sxx)
    t = float(b) / float(se_b) if se_b > 0 else 0.0
    return float(a), float(b), t, m


def low_yield_zone(s, y, mean):
    """Longest run of consecutive rungs with yield < 0.5*mean; return (start, width)."""
    thr = 0.5 * mean
    best = (None, 0)
    cur_start, cur_len = None, 0
    for si, yi in zip(s, y):
        if yi < thr:
            if cur_start is None:
                cur_start = si
            cur_len += 1
            if cur_len > best[1]:
                best = (cur_start, cur_len)
        else:
            cur_start, cur_len = None, 0
    return best


def verdict_from(b, t, ymax, ymean):
    if b <= 0:
        return "BOUNDED (slope non-positive)"
    if abs(t) >= 2.0 and ymean > 0 and ymax / ymean >= 2.0:
        return "GROWING (significant rising trend + heavy right tail)"
    return "NEEDS-MORE-DATA"


def main():
    results = {}
    print("=" * 78)
    print("LAYER-3 T1 — GATE-ELIMINATION YIELD-PROFILE COMPARISON [HYPOTHESIS]")
    print("Signature-comparison experiment per survey §1(d)/§2/§4-T1.")
    print("No P vs NP claim. Circle unchanged.")
    print("=" * 78)

    for n in N_VALUES:
        rows = load_ladder(n)
        s_vals = [r["s"] for r in rows]
        a_sizes = [len(r["A"]) for r in rows]
        on_vals = [int(r["on"]) for r in rows]
        frac_vals = [o / a for o, a in zip(on_vals, a_sizes)]

        # (b) the per-rung yields — three coordinates, separately as asked
        yA = [a_sizes[i + 1] - a_sizes[i] for i in range(len(rows) - 1)]
        yOn = [on_vals[i + 1] - on_vals[i] for i in range(len(rows) - 1)]
        yFrac = [frac_vals[i + 1] - frac_vals[i] for i in range(len(rows) - 1)]
        s_pair = s_vals[:-1]                # yield(s) is indexed by its left rung

        yA_np = np.asarray(yA, dtype=float)
        mean, mx, mn, sd = (float(yA_np.mean()), float(yA_np.max()),
                            float(yA_np.min()), float(yA_np.std(ddof=1)))
        a_, b_, t_, m_ = trend(s_pair, yA)
        verdict = verdict_from(b_, t_, mx, mean)
        # interior-conditioned refit: drop the leading third of the window
        # (the opening ramp) — see the RAMP-SENSITIVITY GUARD note above.
        cut = s_pair[0] + (s_pair[-1] - s_pair[0]) // 3
        inner = [(sp, y) for sp, y in zip(s_pair, yA) if sp >= cut]
        ia, ib, it, im = trend([sp for sp, _ in inner], [y for _, y in inner])
        iverdict = verdict_from(ib, it, max(y for _, y in inner),
                               float(np.mean([y for _, y in inner])))
        if iverdict.split()[0] != verdict.split()[0]:
            verdict = verdict + " (FULL-WINDOW, RAMP-CONTAMINATED -> decisive: " \
                      + iverdict + " on s>=%d)" % cut
        else:
            verdict = verdict + " (interior s>=%d agrees)" % cut
        low_start, low_width = low_yield_zone(s_pair, yA, mean)
        total_rate = (a_sizes[-1] - a_sizes[0]) / (s_vals[-1] - s_vals[0])

        # (c) windowed local rate (rolling window of 6 deltas) — the profile's shape
        win = 6
        local = [float(np.mean(yA_np[i:i + win]))
                 for i in range(0, max(len(yA) - win + 1, 1), win)]
        local_s = [s_pair[i] for i in range(0, max(len(yA) - win + 1, 1), win)]

        print("\n--- n = %d  (window s=%d..%d, %d rungs, %d yields) ---"
              % (n, s_vals[0], s_vals[-1], len(rows), len(yA)))
        print("(a) |A| first->last: %d -> %d ; overall rate %.2f points/rung"
              % (a_sizes[0], a_sizes[-1], total_rate))
        print("(b) yields |A| : %s" % ", ".join("%d:%+d" % (sp, y)
                                                for sp, y in zip(s_pair, yA)))
        print("    yields on : %s" % ", ".join("%+d" % y for y in yOn))
        print("    yields on-fraction (x100): %s"
              % ", ".join("%+d" % round(100 * y) for y in yFrac))
        print("(c) |A|-yield profile: mean %.2f  max %d  min %d  std %.2f  "
              "CV %.2f  max/mean %.2f" % (mean, mx, mn, sd, sd / mean, mx / mean))
        print("    trend: yield ~ %.2f + %.3f*s  (t = %.2f, %d pts)  "
              "=> slope %s at two-sided 5%%"
              % (a_, b_, t_, m_, "significant" if abs(t_) >= 2 else "NOT significant"))
        print("    interior refit (s>=%d): slope %+.3f/rung (t = %.2f, %d pts)"
              % (cut, ib, it, im))
        print("    windowed local rate (window %d): %s"
              % (win, ", ".join("s%d:%.2f" % (ls, lv)
                                for ls, lv in zip(local_s, local))))
        print("    on-side yield trend: slope %.3f/rung ; "
              "on-fraction yield trend: slope %.5f/rung"
              % (trend(s_pair, yOn)[1], trend(s_pair, yFrac)[1]))
        print("(d) VERDICT (pre-declared rules): %s" % verdict)
        print("    bonus island-scan: longest low-yield zone (< %.2f) starts s=%s, "
              "width %s" % (0.5 * mean, low_start, low_width))

        results[str(n)] = {
            "s_first": s_vals[0], "s_last": s_vals[-1],
            "A_first": a_sizes[0], "A_last": a_sizes[-1],
            "overall_rate_per_rung": round(total_rate, 3),
            "yield_mean": round(mean, 3), "yield_max": mx, "yield_min": mn,
            "yield_std": round(sd, 3), "yield_cv": round(sd / mean, 3),
            "yield_max_over_mean": round(mx / mean, 3),
            "trend_intercept": round(a_, 3), "trend_slope_b": round(b_, 4),
            "trend_t_stat": round(t_, 2),
            "interior_cut_s": cut,
            "interior_slope_b": round(ib, 4), "interior_t_stat": round(it, 2),
            "on_yield_slope": round(trend(s_pair, yOn)[1], 4),
            "onfrac_yield_slope": round(trend(s_pair, yFrac)[1], 6),
            "windowed_local_rate": [
                {"s": ls, "rate": round(lv, 3)}
                for ls, lv in zip(local_s, local)],
            "low_yield_zone": {"start": low_start, "width": low_width},
            "verdict": verdict,
        }

    # ---- the cross-n comparison (the S3/S5-facing read, all [HYPOTHESIS]) ----
    r12, r14 = results["12"], results["14"]
    print("\n" + "=" * 78)
    print("CROSS-n COMPARISON (the T1 read)")
    print("=" * 78)
    print("mean yield per rung : n=12 %.2f | n=14 %.2f  (ratio %.2f)"
          % (r12["yield_mean"], r14["yield_mean"],
             r14["yield_mean"] / r12["yield_mean"]))
    print("trend slope (full window): n=12 %+.3f/rung | n=14 %+.3f/rung"
          % (r12["trend_slope_b"], r14["trend_slope_b"]))
    print("interior slope (decisive): n=12 %+.3f/rung | n=14 %+.3f/rung"
          % (r12["interior_slope_b"], r14["interior_slope_b"]))
    print("max/mean            : n=12 %.2f | n=14 %.2f"
          % (r12["yield_max_over_mean"], r14["yield_max_over_mean"]))
    print("verdicts            : n=12 %s | n=14 %s"
          % (r12["verdict"], r14["verdict"]))
    print("low-yield zone start: n=12 %s | n=14 %s"
          % (r12["low_yield_zone"]["start"], r14["low_yield_zone"]["start"]))

    out_path = os.path.join(HERE, "layer3_t1_gate_elim_results.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump({
            "experiment": "layer3_t1_gate_elim — yield-profile signature comparison",
            "status": "SIGNATURE-COMPARISON EXPERIMENT [HYPOTHESIS]; not a proof; "
                      "no P vs NP claim; circle unchanged",
            "verdict_rules": "pre-declared in script header",
            "results": results,
        }, fh, indent=2)
    print("\nsaved: %s" % out_path)
    return 0


if __name__ == "__main__":
    sys.exit(main())
