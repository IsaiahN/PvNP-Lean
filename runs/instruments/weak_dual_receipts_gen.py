#!/usr/bin/env python3
"""
weak_dual_receipts_gen.py — BR3-c-β piece 5's GENERATOR: emits the two window
instances ReceiptTau12.lean and ReceiptTau10.lean from the banked harness output
(record/data/weak_dual_pairs_n12.json, weak_dual_pairs_n10.json — both produced
by weak_dual_pairs.py's n12/n10 windows, every fact carried with its provenance).

ReceiptTau12.lean (the n=12 window, both of the D-checker's rows):
  - rung s=9: the ALL-1 dual shape — WeakDual.lean's WeakDualCert filled with the
    row's A-set (67 points), the 10-point sep core, all-1 weights, and the 45/45
    complete pairwise-witness structure. Receipt: receipt_tau12 (s = 9).
  - rung s=10: the SCALED dual shape — the row's fractional dual (nu* = 10.5,
    halved on 5 points) scaled x2 to integer weights {1, 2}; scaled mass 21 > 20;
    the load bound <= 2 carried by the heavy-pair witnesses (68/68) plus the
    light-triple Btwn3 witnesses (10/10). Receipt: receipt_tau12_scaled (s = 10).
ReceiptTau10.lean (the n=10 window, rung s=12 — the only n=10 row with recorded
  dual weights; rung_n10_results.jsonl does not exist): the scaled shape at full
  strength — A-set 90 points, core 7x2 + 11x1, scaled mass 25 > 2*12 = 24, heavy
  pairs 98/98, light triples 165/165. Receipt: receipt_tau10 (s = 12).

Every emitted fact names its source row; the OFF-side consistency, the Nodup, the
weights, the mass and the betweenness data are all explicit kernel-checked Lean
data. Zero sorries. Filter-level instruments only — no P vs NP claim and no
P != NP claim anywhere.
"""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "record" / "data"
OUTDIR = ROOT / "LeanReceipts" / "LeanReceipts"


def bits_lean(s):
    return "[" + ", ".join("false" if b == "0" else "true" for b in s) + "]"


def btwn_chain(p, q, o):
    """The constructor-chain term proving Btwn p q o for literal bit strings."""
    expr = "WeakDual.Btwn.nil"
    for _ in range(len(p)):
        expr = f"WeakDual.Btwn.cons (by decide) ({expr})"
    return expr


def btwn3_chain(p, q, r, o):
    """The constructor-chain term proving Btwn3 p q r o for literal bit strings."""
    expr = "WeakDual.Btwn3.nil"
    for _ in range(len(p)):
        expr = f"WeakDual.Btwn3.cons (by decide) ({expr})"
    return expr


def permute_btwn(base_expr, src, dst):
    """src/dst 2-tuples of indices; a single comm suffices."""
    if list(src) == list(dst):
        return base_expr
    return f"(WeakDual.Btwn_comm {base_expr})"


def permute_btwn3(base_expr, src, dst):
    """Compose comm12/comm23 adjacent swaps turning a Btwn3 stated at argument
    order `src` (a 3-tuple of indices) into the order `dst`."""
    expr = base_expr
    cur = list(src)
    tgt = list(dst)
    rank = {x: i for i, x in enumerate(tgt)}
    for _ in range(9):
        if cur == tgt:
            break
        for i in (0, 1):
            if cur != tgt and rank[cur[i]] > rank[cur[i + 1]]:
                expr = (f"(WeakDual.Btwn3_comm12 {expr})" if i == 0
                       else f"(WeakDual.Btwn3_comm23 {expr})")
                cur[i], cur[i + 1] = cur[i + 1], cur[i]
    assert cur == tgt, f"permutation failed {src} -> {dst}"
    return expr


def emit_mem_split(lines, hname, items, leaf_emitter, ind):
    """Emit a flat rcases chain splitting `hname : a ∈ [items...]` into one branch
    per item (with a substituted to the item literal) plus a vacuous tail."""
    pad = "  " * ind
    for k, it in enumerate(items):
        lines.append(f"{pad}rcases List.mem_cons.mp {hname} with rfl | {hname}")
        leaf_emitter(lines, k, it, ind)
    lines.append(f"{pad}simp at {hname}")


class Section:
    """One rung's data inside a receipt file."""

    def __init__(self, name, ns, rung, scaled):
        self.file = name
        self.ns = ns
        self.rung = rung
        self.scaled = scaled
        self.n = rung["n"]
        self.s = rung["s"]
        self.A = rung["a_set"]
        self.off = rung["off_points"]
        self.core = rung["core"]
        self.wtname = f"wt_{name}{ns}"
        self.coreN = f"core_{name}{ns}"
        self.offN = f"off_{name}{ns}"
        self.AN = f"A_{name}{ns}"
        self.core1N = f"core1_{name}{ns}"
        self.core2N = f"core2_{name}{ns}"
        if scaled:
            self.heavy = rung["heavy_core"]
            self.light = rung["light_core"]
            self.coreA = self.heavy + self.light  # the cert's core, flat
            self.wtmap = rung["weights"]          # pt -> 1 | 2
        else:
            self.heavy = []
            self.light = self.core
            self.coreA = self.core
            self.wtmap = {pt: 1 for pt in self.core}
        self.lines = []

    def w(self, pt):
        return self.wtmap[pt]

    def lname(self, base):
        return f"{self.ns}{base}" if self.ns else base

    # -- the betweenness witness lemmas (canonical orders only) ---------------

    def emit_pair_witnesses(self, wit_key):
        idx = {pt: i for i, pt in enumerate(self.coreA)}
        self.pwit = {}
        self.pwit_o = {}
        for t in self.rung[wit_key]:
            i, j = idx[t["p"]], idx[t["q"]]
            if i > j:
                i, j = j, i
            nm = self.lname(f"pwit_{i}_{j}")
            self.lines.append(
                f"theorem {nm} : WeakDual.Btwn {bits_lean(self.coreA[i])}"
                f" {bits_lean(self.coreA[j])} {bits_lean(t['o'])} :="
                f" {btwn_chain(t['p'], t['q'], t['o'])}")
            self.pwit[(i, j)] = nm
            self.pwit_o[(i, j)] = t["o"]
        self.lines.append("")

    def emit_triple_witnesses(self):
        idx = {pt: i for i, pt in enumerate(self.light)}
        self.twit = {}
        self.twit_o = {}
        for t in self.rung["light_triples"]:
            trip = tuple(sorted((idx[t["p"]], idx[t["q"]], idx[t["r"]])))
            nm = self.lname(f"twit_{trip[0]}_{trip[1]}_{trip[2]}")
            self.lines.append(
                f"theorem {nm} : WeakDual.Btwn3 {bits_lean(self.light[trip[0]])}"
                f" {bits_lean(self.light[trip[1]])} {bits_lean(self.light[trip[2]])}"
                f" {bits_lean(t['o'])} :="
                f" {btwn3_chain(t['p'], t['q'], t['r'], t['o'])}")
            self.twit[trip] = nm
            self.twit_o[trip] = t["o"]
        self.lines.append("")

    # -- the per-index data lemmas -------------------------------------------

    def pair_leaf(self, lines, j, qpt, ind, ipt):
        pad = "  " * ind
        if j == ipt:
            lines.append(f"{pad}· exact absurd rfl hpq")
            return
        if not self.scaled or self.w(qpt) + self.w(self.coreA[ipt]) >= 3:
            key = (min(ipt, j), max(ipt, j))
            chain = permute_btwn(self.pwit[key], (ipt, j), key)
            lines.append(f"{pad}· exact ⟨{bits_lean(self.pwit_o[key])}, by decide,"
                         f" {chain}⟩")
        else:
            lines.append(f"{pad}· have hw1 : {self.wtname}"
                         f" {bits_lean(self.coreA[ipt])} = {self.w(self.coreA[ipt])}"
                         f" := by decide")
            lines.append(f"{pad}  have hw2 : {self.wtname} {bits_lean(qpt)}"
                         f" = {self.w(qpt)} := by decide")
            lines.append(f"{pad}  rw [hw1, hw2] at hsum")
            lines.append(f"{pad}  omega")

    def emit_pair_data(self):
        nA = len(self.coreA)
        whyp = (f" → {self.wtname} {{}} + {self.wtname} q ≥ 3" if self.scaled else "")
        for i in range(nA):
            pt = self.coreA[i]
            self.lines.append("set_option maxHeartbeats 4000000 in")
            self.lines.append(
                f"theorem {self.lname(f'pair_data_{i}')} : ∀ q ∈ {self.coreN},"
                f" {bits_lean(pt)} ≠ q{whyp.format(bits_lean(pt))} →"
                f" ∃ o ∈ {self.offN}, WeakDual.Btwn {bits_lean(pt)} q o := by")
            self.lines.append("  intro q hq hpq" + (" hsum" if self.scaled else ""))
            self.lines.append(f"  simp only [{self.coreN}] at hq")

            def leaf(lines, k, it, ind, i=i):
                self.pair_leaf(lines, k, it, ind, i)

            emit_mem_split(self.lines, "hq", self.coreA, leaf, 1)
            self.lines.append("")
        # the assembly
        self.lines.append("set_option maxHeartbeats 4000000 in")
        self.lines.append(
            f"theorem {self.lname('pair_data')} : ∀ p ∈ {self.coreN},"
            f" ∀ q ∈ {self.coreN}, p ≠ q{whyp.format('p')} →"
            f" ∃ o ∈ {self.offN}, WeakDual.Btwn p q o := by")
        self.lines.append("  intro p hp q hq hpq" + (" hsum" if self.scaled else ""))
        self.lines.append(f"  simp only [{self.coreN}] at hp")

        def asm_leaf(lines, k, it, ind):
            pad = "  " * ind
            extra = " hsum" if self.scaled else ""
            lines.append(f"{pad}· exact {self.lname(f'pair_data_{k}')} q hq hpq{extra}")

        emit_mem_split(self.lines, "hp", self.coreA, asm_leaf, 1)
        self.lines.append("")

    def tri_leaf(self, lines, jq, k, ind, ipt):
        pad = "  " * ind
        if jq == ipt:
            lines.append(f"{pad}· exact absurd rfl hpq")
            return
        if k == ipt:
            lines.append(f"{pad}· exact absurd rfl hpr")
            return
        if jq == k:
            lines.append(f"{pad}· exact absurd rfl hqr")
            return
        trip = tuple(sorted((ipt, jq, k)))
        chain = permute_btwn3(self.twit[trip], trip, (ipt, jq, k))
        lines.append(f"{pad}· exact ⟨{bits_lean(self.twit_o[trip])}, by decide,"
                     f" {chain}⟩")

    def emit_tri_data(self):
        nL = len(self.light)
        for i in range(nL):
            pt = self.light[i]
            self.lines.append("set_option maxHeartbeats 4000000 in")
            self.lines.append(
                f"theorem {self.lname(f'tri_data_{i}')} : ∀ q ∈ {self.core1N},"
                f" ∀ r ∈ {self.core1N}, {bits_lean(pt)} ≠ q →"
                f" {bits_lean(pt)} ≠ r → q ≠ r →"
                f" ∃ o ∈ {self.offN}, WeakDual.Btwn3 {bits_lean(pt)} q r o := by")
            self.lines.append("  intro q hq r hr hpq hpr hqr")
            self.lines.append(f"  simp only [{self.core1N}] at hq")
            self.lines.append(f"  simp only [{self.core1N}] at hr")
            pad = "    "
            for jq in range(nL):
                self.lines.append(f"{pad}rcases List.mem_cons.mp hq with rfl | hq")
                first = True
                for k in range(nL):
                    if first:
                        self.lines.append(f"{pad}  · rcases List.mem_cons.mp hr with rfl | hr")
                        first = False
                    else:
                        self.lines.append(f"{pad}    rcases List.mem_cons.mp hr with rfl | hr")
                    self.tri_leaf(self.lines, jq, k, 4, i)
                self.lines.append(f"{pad}    simp at hr")
            self.lines.append(f"{pad}simp at hq")
            self.lines.append("")
        # the assembly over the light support
        self.lines.append("set_option maxHeartbeats 4000000 in")
        self.lines.append(
            f"theorem {self.lname('tri_data_full')} : ∀ p ∈ {self.core1N},"
            f" ∀ q ∈ {self.core1N}, ∀ r ∈ {self.core1N},"
            f" p ≠ q → p ≠ r → q ≠ r →"
            f" ∃ o ∈ {self.offN}, WeakDual.Btwn3 p q r o := by")
        self.lines.append("  intro p hp q hq r hr hpq hpr hqr")
        self.lines.append(f"  simp only [{self.core1N}] at hp")

        def tasm_leaf(lines, k, it, ind):
            pad = "  " * ind
            lines.append(f"{pad}· exact {self.lname(f'tri_data_{k}')}"
                         f" q hq r hr hpq hpr hqr")

        emit_mem_split(self.lines, "hp", self.light, tasm_leaf, 1)
        self.lines.append("")

    # -- the section's certificate + receipt ---------------------------------

    def emit_cert_and_receipt(self, receipt_name, receipt_comment):
        wtname, coreN, offN, AN = self.wtname, self.coreN, self.offN, self.AN
        bound = 2 if self.scaled else 1
        if self.scaled:
            # wt1_mem bridge
            self.lines.append(
                f"theorem {self.lname('wt1_mem')} : ∀ a ∈ {coreN}, {wtname} a = 1"
                f" → a ∈ {self.core1N} := by")
            self.lines.append("  intro a ha h1")
            self.lines.append(f"  simp only [{self.coreN}] at ha")

            def w1_leaf(lines, k, it, ind):
                pad = "  " * ind
                if self.w(it) == 1:
                    lines.append(f"{pad}· decide")
                else:
                    lines.append(f"{pad}· exact absurd h1 (by decide)")

            emit_mem_split(self.lines, "ha", self.coreA, w1_leaf, 1)
            self.lines.append("")
            # the general tri_data (Cert2's 5th component)
            self.lines.append(
                f"theorem {self.lname('tri_data')} : ∀ p ∈ {coreN},"
                f" ∀ q ∈ {coreN}, ∀ r ∈ {coreN}, p ≠ q → p ≠ r → q ≠ r →")
            self.lines.append(
                f"    {wtname} p + {wtname} q ≤ 2 → {wtname} p + {wtname} r ≤ 2 →"
                f" {wtname} q + {wtname} r ≤ 2 →"
                f" {wtname} p + {wtname} q + {wtname} r ≥ 3 →")
            self.lines.append(
                f"    ∃ o ∈ {offN}, WeakDual.Btwn3 p q r o := by")
            self.lines.append(
                "  intro p hp q hq r hr hpq hpr hqr h12 h13 h23 hsum")
            self.lines.append(f"  have hw := {wtname}_le{bound}")
            self.lines.append(f"  have w1 : {wtname} p = 1 := by omega")
            self.lines.append(f"  have w2 : {wtname} q = 1 := by omega")
            self.lines.append(f"  have w3 : {wtname} r = 1 := by omega")
            self.lines.append(
                f"  exact {self.lname('tri_data_full')} ({self.lname('wt1_mem')} p hp w1)"
                f" ({self.lname('wt1_mem')} q hq w2) ({self.lname('wt1_mem')} r hr w3)"
                f" hpq hpr hqr")
            self.lines.append("")
            # the certificate
            self.lines.append(
                f"theorem {self.lname('cert')} : WeakDual.WeakDualCert2 {offN}"
                f" {coreN} {wtname} {self.s} :=")
            self.lines.append(
                f"  ⟨{coreN}_on, {coreN}_nodup, {wtname}_le{bound},"
                f" {self.lname('pair_data')}, {self.lname('tri_data')}, by decide⟩")
            self.lines.append("")
            errfn = (f"WeakDual.weak_dual_err2_of_cert {offN} {coreN} {wtname}"
                     f" {self.s} {self.lname('cert')}")
        else:
            self.lines.append(
                f"theorem {self.lname('cert')} : WeakDual.WeakDualCert {offN}"
                f" {coreN} {wtname} {self.s} :=")
            self.lines.append(
                f"  ⟨{coreN}_on, {coreN}_nodup, {wtname}_le{bound},"
                f" {self.lname('pair_data')}, by decide⟩")
            self.lines.append("")
            errfn = (f"WeakDual.weak_dual_err_of_cert {offN} {coreN} {wtname}"
                     f" {self.s} {self.lname('cert')}")
        # the receipt
        self.lines.append(f"/-- {receipt_comment} -/")
        self.lines.append(
            f"theorem {receipt_name} : ∀ terms : List (List Lit),"
            f" terms.length = {self.s} →")
        self.lines.append(f"    ∃ a ∈ {AN}, dnfVal terms a ≠ satOfBits a :=")
        self.lines.append("  fun terms hlen => by")
        self.lines.append("    obtain ⟨a, ha, hne⟩ :=")
        self.lines.append(
            f"      WeakDual.err_unconditional_of {offN} {coreN} terms {offN}_off")
        self.lines.append(f"        (fun hadm => {errfn} terms hlen hadm)")
        self.lines.append("    refine ⟨a, ?_, hne⟩")
        self.lines.append("    rcases List.mem_append.mp ha with h | h")
        self.lines.append(f"    · exact {offN}_sub a h")
        self.lines.append(f"    · exact {coreN}_sub a h")
        self.lines.append("")


def emit_literals(lines, defname, comment, pts, n):
    lines.append(f"-- {comment} ({len(pts)} points, {n} bits each)")
    lines.append(f"def {defname} : List (List Bool) := [")
    for i, pt in enumerate(pts):
        lines.append(f"  {bits_lean(pt)}" + ("," if i < len(pts) - 1 else "]"))
    lines.append("")


def write_file(name, sections, out_path):
    L = []
    w = L.append
    first = sections[0]

    w("import LeanReceipts.Statement")
    w("import LeanReceipts.WeakDual")
    w("import LeanReceipts.WeakDualExt")
    w("import Mathlib.Tactic")
    w("")
    w("/-!")
    w(f"# {name} — the BR3-c-β window receipts at the n={first['sec'].n} window")
    w("")
    for sec in sections:
        rung = sec["sec"].rung
        scaled = sec["sec"].scaled
        w(f"## the s={rung['s']} rung — data provenance: `{rung['source_file']}`,"
          f" row {rung['source_row']}.")
        w("The harness `PvNP-Lean/runs/instruments/weak_dual_pairs.py` (window"
          f" `{rung['window']}`) extracted this certificate and verified, at that rung:")
        w("  * THE PARSER CHECK (first, per the honesty rules): the ON/OFF split")
        w("    recomputed by the toy satOfBits semantics matches the row's own counts")
        w(f"    ({len(rung['on_points'])} ON / {len(rung['off_points'])} OFF).")
        w("  * the dual core is Nodup, inside the A-set, and all-ON;")
        if scaled:
            w(f"  * the dual solution is FRACTIONAL (the row's nu* ="
              f" {rung['fractional_nu']}); scaled x2 it is integral, weights 1 and 2,")
            w(f"    scaled mass W' = {rung['mass']} > 2*s = {2 * rung['s']};")
            w("  * the pairwise hypothesis is INCOMPLETE over the full core ("
              f"{rung['pair_coverage']['covered']}/{rung['pair_coverage']['total']}"
              f" = {rung['pair_coverage']['fraction']:.4f} — the F-datum; the")
            w("    uncovered pairs are weight-1+weight-1 and their co-cubes are")
            w("    exhibited in the harness bank), so the receipt's load bound <= 2 is")
            w("    carried by the HEAVY-PAIR witnesses ("
              f"{len(rung['heavy_pair_witnesses'])}/"
              f"{len(rung['heavy_pair_witnesses']) + len(rung['heavy_pair_failures'])})"
              " and the LIGHT-TRIPLE Btwn3 witnesses ("
              f"{len(rung['light_triples'])}/"
              f"{len(rung['light_triples']) + len(rung['light_triple_failures'])});")
            w(f"  * the brute-force cross-check over all 3^{rung['n']} cubes agrees:")
            w(f"    max admissible scaled load {rung['brute_force_max_load']['max']}.")
            for u in rung["uncovered_pairs"]:
                w(f"  F-datum pair: p={u['p']} q={u['q']} co-cube={u['co_cube']}")
        else:
            w(f"  * the dual weights are all 1 (mass W = {rung['mass']} > s ="
              f" {rung['s']});")
            w("  * the pairwise witness census is COMPLETE: "
              f"{rung['pair_coverage']['covered']}/{rung['pair_coverage']['total']}"
              f" = {rung['pair_coverage']['fraction']:.4f} — every admissible cube")
            w("    covers at most one core point (WeakDual.lean's verbatim shape).")
        w("")
    w("Every fact here is explicit kernel-checked Lean data (the literals below);")
    w("zero sorries. Filter-level receipts only — no P vs NP claim and no P != NP")
    w("claim anywhere.")
    w("-/")
    w("")
    w(f"namespace {name}")
    w("")

    for sec in sections:
        S = sec["sec"]
        # the literals
        emit_literals(L, S.AN, f"the A-set, verbatim from the s={S.s} row", S.A, S.n)
        L.append("")
        emit_literals(L, S.offN,
                      f"the OFF members (the toy split matched the row's counts)",
                      S.off, S.n)
        L.append("")
        if S.scaled:
            emit_literals(L, S.core1N,
                          f"the light (weight-1) dual support", S.light, S.n)
            L.append("")
            emit_literals(L, S.core2N,
                          f"the heavy (weight-2) dual support", S.heavy, S.n)
            L.append("")
        emit_literals(L, S.coreN,
                      f"the dual core (the row's sep/support list)", S.coreA, S.n)
        L.append("")
        # the weight function
        w(f"/-- the {'scaled' if S.scaled else 'all-1'} dual weights (the row's"
          f" dual, scaled x2). -/")
        w(f"def {S.wtname} (a : List Bool) : Nat :=")
        entries = ([(pt, 2) for pt in S.heavy] if S.scaled else []) + \
                  ([(pt, 1) for pt in S.light] if S.scaled
                   else [(pt, 1) for pt in S.core])
        chain = "0"
        for pt, val in reversed(entries):
            chain = f"(if a = {bits_lean(pt)} then {val} else {chain})"
        w(f"  {chain}")
        w("")
        # the basic certificate lemmas
        w(f"theorem {S.coreN}_nodup : {S.coreN}.Nodup := by decide")
        w("")

        def trivial_leaf(marker):
            def leaf(lines, k, it, ind):
                pad = "  " * ind
                lines.append(f"{pad}· {marker}")
            return leaf

        w(f"theorem {S.coreN}_on : ∀ a ∈ {S.coreN}, satOfBits a = true := by")
        w("  intro a ha")
        w(f"  simp only [{S.coreN}] at ha")
        emit_mem_split(L, "ha", S.coreA, trivial_leaf("decide"), 1)
        w("")
        w(f"theorem {S.offN}_off : WeakDual.AllOff {S.offN} := by")
        w("  intro o ho")
        w(f"  simp only [{S.offN}] at ho")
        emit_mem_split(L, "ho", S.off, trivial_leaf("decide"), 1)
        w("")
        w(f"theorem {S.offN}_sub : ∀ o ∈ {S.offN}, o ∈ {S.AN} := by")
        w("  intro o ho")
        w(f"  simp only [{S.offN}] at ho")
        emit_mem_split(L, "ho", S.off, trivial_leaf("decide"), 1)
        w("")
        w(f"theorem {S.coreN}_sub : ∀ a ∈ {S.coreN}, a ∈ {S.AN} := by")
        w("  intro a ha")
        w(f"  simp only [{S.coreN}] at ha")
        emit_mem_split(L, "ha", S.coreA, trivial_leaf("decide"), 1)
        w("")
        w(f"theorem {S.wtname}_le{2 if S.scaled else 1} : ∀ a ∈ {S.coreN},"
          f" {S.wtname} a ≤ {2 if S.scaled else 1} := by")
        w("  intro a ha")
        w(f"  simp only [{S.coreN}] at ha")
        emit_mem_split(L, "ha", S.coreA, trivial_leaf("decide"), 1)
        w("")
        w(f"theorem {S.wtname}_mass : WeakDual.wtMass {S.coreN} {S.wtname} ="
          f" {S.rung['mass']} := by decide")
        w("")
        # the betweenness data (the Section appends directly into the file list)
        S.lines = L
        if S.scaled:
            w(f"-- the heavy-pair witnesses (Btwn), canonical i<j orders")
            S.emit_pair_witnesses("heavy_pair_witnesses")
            w(f"-- the light-triple witnesses (Btwn3), canonical i<j<k orders")
            S.emit_triple_witnesses()
            S.emit_pair_data()
            S.emit_tri_data()
        else:
            w(f"-- the pair witnesses (Btwn), all core pairs, canonical i<j orders")
            S.emit_pair_witnesses("triples")
            S.emit_pair_data()
        # the certificate + the receipt
        S.emit_cert_and_receipt(sec["receipt"], sec["comment"])
        w("")

    w(f"end {name}")
    text = "\n".join(L) + "\n"
    out_path.write_text(text, encoding="utf-8")
    print(f"emitted: {out_path} ({len(text)} chars, {text.count(chr(10))} lines)")


def main():
    n12 = json.loads((DATA / "weak_dual_pairs_n12.json").read_text())
    n10 = json.loads((DATA / "weak_dual_pairs_n10.json").read_text())
    sections12 = [
        {"sec": Section("ReceiptTau12", "", n12["9"], scaled=False),
         "receipt": "receipt_tau12",
         "comment": ("THE n=12 WINDOW'S RECEIPT at the s=9 rung: every 9-term DNF "
                     "errs somewhere on the A-set (the all-1 dual shape: mass "
                     "10 > 9, so tau(12) >= 10 at this certificate).")},
        {"sec": Section("ReceiptTau12", "s10_", n12["10"], scaled=True),
         "receipt": "receipt_tau12_scaled",
         "comment": ("THE n=12 WINDOW'S RECEIPT at the s=10 rung: every 10-term "
                     "DNF errs somewhere on the A-set (the scaled-dual shape: "
                     "mass 21 > 2*10, so tau(12) >= 11 at this certificate).")},
    ]
    write_file("ReceiptTau12", sections12, OUTDIR / "ReceiptTau12.lean")
    sections10 = [
        {"sec": Section("ReceiptTau10", "", n10["12"], scaled=True),
         "receipt": "receipt_tau10",
         "comment": ("THE n=10 WINDOW'S RECEIPT at the s=12 rung: every 12-term "
                     "DNF errs somewhere on the A-set (the scaled-dual shape: "
                     "mass 25 > 2*12, so tau(10) >= 13 at this certificate).")},
    ]
    write_file("ReceiptTau10", sections10, OUTDIR / "ReceiptTau10.lean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
