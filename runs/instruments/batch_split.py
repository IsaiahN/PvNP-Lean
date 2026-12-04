"""THE BATCH SPLIT (the growth-law audit's artifact-fix instrument).

record/data/growth_law_reformulation.json (2026-12-03) found that the
falsifier_watch's F4 fires at s=16-19 and the s=20 '+17' fire were
CROSS-BATCH ARTIFACTS: the 29 rows of record/data/rung_n16_results.jsonl
are TWO measurement batches interleaved by s. The rows carry no batch
field, so this utility recovers the batches from the A-set content:

  batch A (14-bit covers): s = 1, 16-24   (10 rows)
  batch B (16-bit covers): s = 1-19       (19 rows)

Rule (batch identification by A-set content matching): two rows belong
to the same batch iff their A-sets are equal or one is a strict subset
of the other - within a run the covers grow by nesting, so each batch's
A-sets chain, while the two batches' covers (different cover content at
the shared rungs s=16-19) never nest into each other. Rows with empty
A-sets get singleton batches (nothing to match on).

Pair checks are then run WITHIN each batch only, and only across
consecutive rungs of that batch:
  F2b  nu(s+1) <= nu(s)                (plateau/regress)
  F3b  off(s+1) == off(s)              (the ball froze)
  F4   on(s+1) - on(s) >= +2           (the tip forced wrong)
  Q2b  |A(s+1)| <= |A(s)|              (A-set stopped growing)
Cross-batch pairs (the same rung read by two batches) and gap-spanning
pairs (a batch missing rungs) get NO pair-check verdict.

This is the corrected-falsifier read the audit asked for: the interleaved
oscillation was in the row ORDER, not in the data. The within-batch fires
that survive are REAL datums and are reported as such - in particular the
batch-A s=20 jump is +6 (42->48), which STILL fires F4 within-batch.

Exit 0 always: this is a reporting instrument, not a gate (the gate
stays in falsifier_watch.py, which now embeds the same batch split).
With --tag, a sidecar JSONL (input path + '.batched.jsonl') is written
with each row's batch id - the audit's 'tag every row with its batch id'
requirement - without touching the source file.

Usage: python batch_split.py [jsonl_path] [--tag]

NO P vs NP claim and NO P != NP claim anywhere in this file or its output.
"""
import json
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")


def load_rows(path):
    rows = []
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            rows.append(json.loads(line))
    return rows


def a_set(row):
    a = row.get("A")
    return frozenset(a) if isinstance(a, list) and a else None


def detect_batches(rows):
    """Union rows whose A-sets are equal or nested. Returns (batch_of, names)
    where batch_of maps row index -> batch name; rows with empty/missing
    A-sets get singleton batches."""
    n = len(rows)
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    sets = [a_set(r) for r in rows]
    for i in range(n):
        if sets[i] is None:
            continue
        for j in range(i + 1, n):
            if sets[j] is None:
                continue
            si, sj = sets[i], sets[j]
            if si == sj or si < sj or sj < si:
                ri, rj = find(i), find(j)
                if ri != rj:
                    parent[rj] = ri
    names = {}
    batch_of = []
    for i in range(n):
        root = find(i) if sets[i] is not None else ("solo", i)
        if root not in names:
            names[root] = "B%d" % (len(names) + 1)
        batch_of.append(names[root])
    return batch_of, sorted(set(batch_of))


def within_batch_checks(rows, batch_of):
    """F2b/F3b/F4/Q2b restricted to within-batch, consecutive-rung pairs."""
    fires = []
    gaps = []
    batches = {}
    for i, r in enumerate(rows):
        batches.setdefault(batch_of[i], []).append(r)
    for bname in sorted(batches):
        brows = sorted(batches[bname], key=lambda r: r["s"])
        prev = None
        for r in brows:
            s, nu = r["s"], r.get("nu")
            on, off = r.get("on", 0), r.get("off", 0)
            a = a_set(r)
            if prev is not None:
                ps, pnu = prev["s"], prev.get("nu")
                poff, pon = prev.get("off", 0), prev.get("on", 0)
                if s != ps + 1:
                    gaps.append((bname, ps, s))
                else:
                    if pnu is not None and nu is not None and nu <= pnu:
                        fires.append(("F2b", s, bname,
                                      "nu(%d)=%s <= nu(%d)=%s - the mass stopped climbing" % (s, nu, ps, pnu)))
                    if off == poff:
                        fires.append(("F3b", s, bname,
                                      "off(%d)=%s == off(%d) - the ball stopped growing" % (s, off, ps)))
                    if on - pon >= 2:
                        fires.append(("F4", s, bname,
                                      "ON jumped %s->%s (+%s) - the tip forced wrong" % (pon, on, on - pon)))
                    if a is not None and a_set(prev) is not None and len(a) <= len(a_set(prev)):
                        fires.append(("Q2b", s, bname,
                                      "A-size did not grow within the batch (%d <= %d)" % (len(a), len(a_set(prev)))))
            prev = r
    return fires, gaps


def file_order_pair_fires(rows):
    """The ORIGINAL falsifier_watch pair logic (single prev over the
    s-sorted file order, batch-blind) - used only to account for which of
    its fires were cross-batch artifacts."""
    fires = []
    rows = sorted(rows, key=lambda r: r["s"])
    prev = None
    for r in rows:
        s, nu = r["s"], r.get("nu")
        on, off = r.get("on", 0), r.get("off", 0)
        a = a_set(r)
        if prev is not None:
            ps, pnu = prev["s"], prev.get("nu")
            poff, pon = prev.get("off", 0), prev.get("on", 0)
            pa = a_set(prev)
            if pnu is not None and nu is not None and nu <= pnu:
                fires.append(("F2b", s, "file-order", "nu(%d)=%s <= nu(%d)=%s" % (s, nu, ps, pnu)))
            if off == poff:
                fires.append(("F3b", s, "file-order", "off(%d)=%s == off(%d)" % (s, off, ps)))
            if on - pon >= 2:
                fires.append(("F4", s, "file-order", "ON jumped %s->%s (+%s)" % (pon, on, on - pon)))
            if pa is not None and a is not None and len(a) <= len(pa):
                fires.append(("Q2b", s, "file-order", "A-size did not grow (%d <= %d)" % (len(a), len(pa))))
        prev = r
    return fires


def main():
    here = Path(__file__).resolve()
    candidates = [
        Path(sys.argv[1]) if len(sys.argv) > 1 and not sys.argv[1].startswith("-") else None,
        here.parents[3] / "record" / "data" / "rung_n16_results.jsonl",
        here.parents[2] / "record" / "data" / "rung_n16_results.jsonl",
    ]
    path = next((c for c in candidates if c and c.exists()), None)
    if path is None:
        print("no JSONL found - nothing to split")
        return 0
    rows = load_rows(path)
    if not rows:
        print("the JSONL is empty - nothing to split")
        return 0

    batch_of, names = detect_batches(rows)
    print("THE BATCH SPLIT: %s" % path)
    print("  %d rows -> %d batches (A-set content chaining; no batch field in the source)" % (len(rows), len(names)))
    for b in names:
        bidx = [i for i in range(len(rows)) if batch_of[i] == b]
        bs = sorted(set(rows[i]["s"] for i in bidx))
        fam = len(rows[bidx[0]]["A"][0]) if rows[bidx[0]].get("A") else 0
        print("  %s: %d rows, s=%s (cover width %d)" % (b, len(bidx), bs, fam))
    shared = sorted(set(s for s in set(r["s"] for r in rows)
                        if sum(1 for r in rows if r["s"] == s) > 1))
    if shared:
        print("  shared rungs (both batches present, covers differ): s=%s" % shared)

    print()
    print("THE WITHIN-BATCH TRAJECTORIES (on(s) and the deltas):")
    fires, gaps = within_batch_checks(rows, batch_of)
    fire_keys = {(f, s, b) for f, s, b, _ in fires}
    batches = {}
    for i, r in enumerate(rows):
        batches.setdefault(batch_of[i], []).append(r)
    for b in sorted(batches):
        brows = sorted(batches[b], key=lambda r: r["s"])
        parts = []
        prev = None
        for r in brows:
            if prev is not None:
                d = r.get("on", 0) - prev.get("on", 0)
                tag = ""
                if ("F4", r["s"], b) in fire_keys:
                    tag = " F4-FIRES"
                elif r["s"] != prev["s"] + 1:
                    tag = " (gap: %d rungs missing)" % (r["s"] - prev["s"] - 1)
                parts.append("s=%d:%d(+%s)%s" % (r["s"], r.get("on", 0), d, tag))
            else:
                parts.append("s=%d:%d" % (r["s"], r.get("on", 0)))
            prev = r
        print("  %s: %s" % (b, " -> ".join(parts)))

    print()
    print("THE CORRECTED PAIR-CHECK VERDICTS (within-batch, consecutive rungs only):")
    if not fires:
        print("  no within-batch pair fire")
    for f, s, b, detail in fires:
        print("  %s FIRED at s=%s (%s): %s" % (f, s, b, detail))
    if gaps:
        for b, ps, s in gaps:
            print("  GAP-SKIPPED (%s): s=%d -> s=%d spans missing rungs - no pair verdict" % (b, ps, s))
    f2b = [f for f in fires if f[0] == "F2b"]
    q2b = [f for f in fires if f[0] == "Q2b"]
    print("  F2b (nu plateau/regress): %d within-batch fire(s)" % len(f2b))
    print("  Q2b (A-size growth): %d within-batch fire(s)" % len(q2b))

    # the artifact accounting: what the batch-blind file-order pairs fired
    # that the within-batch restriction removes (or newly exposes),
    # matched by (falsifier id, rung) with multiplicity
    print()
    print("THE ARTIFACT ACCOUNTING (file-order pairs vs within-batch pairs):")
    orig = file_order_pair_fires(rows)
    from collections import Counter
    orig_c = Counter((f, s) for f, s, _, _ in orig)
    with_c = Counter((f, s) for f, s, _, _ in fires)
    removed = [o for o in orig if orig_c[(o[0], o[1])] > with_c[(o[0], o[1])]]
    kept = [o for o in orig if orig_c[(o[0], o[1])] <= with_c[(o[0], o[1])]]
    exposed = [w for w in fires if with_c[(w[0], w[1])] > orig_c[(w[0], w[1])]]
    print("  file-order (batch-blind) pair fires: %d; within-batch fires: %d" % (len(orig), len(fires)))
    for f, s, _, detail in removed:
        print("    REMOVED as cross-batch artifact: %s at s=%s: %s" % (f, s, detail))
    for f, s, _, detail in kept:
        print("    KEPT (also fires within-batch): %s at s=%s" % (f, s))
    for f, s, _, detail in exposed:
        print("    NEWLY EXPOSED within-batch (was invisible to the batch-blind order): %s at s=%s: %s" % (f, s, detail))

    print()
    print("HONESTY: the cross-batch interleave artifacts are removed; the")
    print("within-batch fires that remain are real datums - note the batch-A")
    print("s=20 jump is +6 (42->48), which still fires F4 WITHIN-batch.")
    print("Empirical filter analysis of banked rows only. NO P vs NP claim")
    print("and NO P != NP claim anywhere in this output.")

    if "--tag" in sys.argv:
        out = path.with_suffix(path.suffix + ".batched.jsonl")
        with out.open("w", encoding="utf-8") as fh:
            for i, r in enumerate(rows):
                rr = dict(r)
                rr["batch"] = batch_of[i]
                fh.write(json.dumps(rr) + "\n")
        print("batch-tagged sidecar written: %s" % out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
