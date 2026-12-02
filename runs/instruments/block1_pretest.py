"""B1's EMPIRICAL PRE-TEST (run 331): the O1 feasibility side.

For each rung of the n=12 ladder: the observed dual w (mass = the rung's nu*),
the rule's actual selection p (an ON point of rung s+1 absent at rung s), and
the extended dual w' = w + {p -> 1}. B1's O1 claim: w' stays feasible — every
minimal weight-subset containing the p-entry has its tightest cube covering an
OFF point of A_s. A failure at an INTEGRAL step is a B1-falsifier candidate; a
failure at a FRACTIONAL step is B2's stall data (expected — the island's
shape-clusters force the half-weights).

Ported machinery: the exact minimal-combos feasibility check (the calibration
instrument's method, weights snapped to the /12 grid — quarters included).
Pure stdlib + the rung jsonl records. No P vs NP claim.
"""
import itertools
import json
import math
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
N = 12
MASK = (1 << N) - 1


def snap(w):
    for denom in (2, 3, 4, 6):
        for k in range(denom + 1):
            if abs(w - k / denom) < 1e-3:
                return k / denom
    raise ValueError(f"unsnappable {w}")


def minimal_combos(avail):
    """All minimal multisets with sum > 1 (any single removal drops to <= 1)."""
    wmin = min(w for w, c in avail if c > 0)
    maxk = int(math.ceil(2.0 / wmin))
    out = []

    def dfs(idx, counts, ssum, size):
        if ssum > 1.0 + 1e-9:
            if all(ssum - w <= 1.0 + 1e-9 for w in counts):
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


def tightest_covers(f1, f0, pts):
    return all(((p & f1) == f1) and ((p & f0) == 0) for p in pts)


def extended_feasible(rung, p):
    """w' = w + {p -> 1}: feasible iff no minimal combo containing the 1-entry
    instantiates with an OFF-free tightest cube."""
    supp = rung["supp"]          # [(point, weight)]
    off = rung["off"]
    cnt = {}
    for _, w in supp:
        c = round(w * 12)
        cnt[c] = cnt.get(c, 0) + 1
    cnt[12] = cnt.get(12, 0) + 1  # the p-entry at weight 1
    avail = sorted((c / 12.0, n) for c, n in cnt.items())
    pools = {}
    for i, (pt, w) in enumerate(supp):
        pools.setdefault(round(w * 12) / 12.0, []).append(i)
    pslot = len(supp)            # the p-entry's slot
    pools.setdefault(1.0, []).append(pslot)
    pts_all = [pt for pt, _ in supp] + [p]
    for combo in minimal_combos(avail):
        if combo.get(1.0, 0) < 1:
            continue
        classes = [w for w in sorted(combo) if combo[w] > 0]
        per_class = []
        ok = True
        for w in classes:
            c = combo[w]
            pool = pools.get(w, [])
            if len(pool) < c:
                ok = False
                break
            if w == 1.0:
                rest = [i for i in pool if i != pslot]
                if len(rest) < c - 1:
                    ok = False
                    break
                per_class.append([(pslot,) + t for t in itertools.combinations(rest, c - 1)])
            else:
                per_class.append(list(itertools.combinations(pool, c)))
        if not ok:
            continue
        for pick in itertools.product(*per_class):
            inst = tuple(x for t in pick for x in t)
            pts = [pts_all[i] for i in inst]
            f1 = 0
            f0 = MASK
            for q in pts:
                f1 |= q
                f0 &= ~q & MASK
            # the p-entry must be IN the combo (forced): p is at weight 1 and
            # combo[1.0] >= 1 with pslot forced into the weight-1 selections
            if not tightest_covers(f1, f0, off):
                return False
    return True


def main():
    rows = [json.loads(l) for l in
            (Path("record/data/rung_n12_results.jsonl"))
            .read_text(encoding="utf-8").splitlines() if l.strip()]
    rows = [r for r in rows if r.get("w")]
    rows.sort(key=lambda r: r["s"])
    rungs = {}
    for r in rows:
        wmap = {int(k, 2): snap(float(v)) for k, v in r["w"].items()}
        supp = sorted((p, w) for p, w in wmap.items() if w > 1e-9)
        off = [int(x, 2) for x in r["A"] if int(x, 2) not in wmap]
        on = set(wmap)
        rungs[r["s"]] = {"supp": supp, "off": off, "on": on, "nu": r["nu"]}
    ss = sorted(rungs)
    print(f"{len(ss)} rungs s={ss[0]}..{ss[-1]}")
    integral_ok = frac_fail = integral_fail = 0
    for s, s2 in zip(ss, ss[1:]):
        r1, r2 = rungs[s], rungs[s2]
        nu1 = r1["nu"]
        kind = "integral" if abs(nu1 - (s + 1)) < 1e-6 else "fractional"
        # the rule's actual selections: the next rung's new ON points
        new_on = sorted(r2["on"] - r1["on"])
        if not new_on:
            print(f"s={s}->{s2} ({kind}): no new ON point recorded - skipped")
            continue
        results = []
        for p in new_on:
            if p in r1["on"]:
                continue
            feas = extended_feasible(r1, p)
            results.append((p, feas))
        n_ok = sum(1 for _, f in results if f)
        status = f"{n_ok}/{len(results)} feasible"
        if kind == "integral":
            if n_ok == len(results):
                integral_ok += 1
            else:
                integral_fail += 1
            print(f"s={s}->{s2} ({kind}): {status} "
                  f"{'B1-SUPPORT' if n_ok == len(results) else 'B1-FALSIFIER CANDIDATE'}")
        else:
            if n_ok < len(results):
                frac_fail += 1
                print(f"s={s}->{s2} ({kind}): {status} - B2 stall-zone data (expected)")
            else:
                print(f"s={s}->{s2} ({kind}): {status}")
    print(f"\nINTEGRAL steps: {integral_ok} full-feasible, {integral_fail} with failures")
    print(f"FRACTIONAL steps with failures (B2's zone): {frac_fail}")
    out = {
        "test": "B1's O1 empirical pre-test (the extended-dual feasibility on the rule's actual selections)",
        "integral_ok": integral_ok, "integral_fail": integral_fail,
        "fractional_fail_steps": frac_fail,
        "note": "integral failures = B1-falsifier candidates; fractional failures = B2's stall data (expected). No P vs NP claim.",
    }
    Path("record/data/block1_pretest.json").write_text(json.dumps(out, indent=1), encoding="utf-8")
    print("wrote record/data/block1_pretest.json")


if __name__ == "__main__":
    main()
