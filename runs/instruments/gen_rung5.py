"""Generate Rung5.lean: rung five - the certificate subset vs 5-term DNFs.
Adapted from gen_rung4.py: k = 6 certified ON points, s = 5 cubes, the pair targets computed
from the tightest cubes, the pigeonhole tree generated for 6 points / 5 cubes."""
from pathlib import Path

F, T = False, True

def bl(bs):
    return "[" + ", ".join("true" if b else "false" for b in bs) + "]"

# the six certified ON points (the LP's weight-1 set, run 191) and the OFF pool
ON = {
    'c1': [F,T,T,F,F,F,F,F],
    'b':  [T,F,F,F,F,F,F,T],
    'e':  [T,F,T,F,F,T,F,F],
    'a3': [T,F,T,F,T,F,F,F],
    'a4': [T,T,T,F,F,F,T,F],
    'f':  [T,T,T,F,T,T,F,F],
}
OFF = {
    'fls': [F,F,F,F,F,F,F,F],
    'o2':  [T,F,T,F,F,F,F,F],
    'o3':  [F,F,F,T,F,F,F,F],
    'o4':  [F,F,F,F,T,F,F,F],
    'o5':  [T,T,F,F,F,F,F,F],
    'o6':  [T,T,T,F,F,F,F,F],
    'o7':  [F,F,F,F,F,F,T,F],
    'o8':  [T,F,F,F,F,F,T,F],
    'o9':  [T,T,F,F,F,F,T,F],
    'o10': [T,T,F,F,T,F,F,F],
    'o11': [T,F,T,F,T,T,F,F],
}
ONAMES = list(ON)
OFFNAMES = list(OFF)

def tightest(x, y):
    return ['*' if x[i] != y[i] else x[i] for i in range(len(x))]

def covers(pat, x):
    return all(pat[i] in ('*', x[i]) for i in range(len(pat)))

PAIR_TARGET = {}
for i in range(len(ONAMES)):
    for j in range(i + 1, len(ONAMES)):
        xi, xj = ONAMES[i], ONAMES[j]
        tc = tightest(ON[xi], ON[xj])
        tgts = [nm for nm in OFFNAMES if covers(tc, OFF[nm])]
        assert tgts, ("co-coverable pair - not separated!", xi, xj, tc)
        PAIR_TARGET[(xi, xj)] = tgts[0]
USED_OFF = sorted({PAIR_TARGET[k] for k in PAIR_TARGET})
EXISTING = {('b', 'a3'): 'geo_b_a3', ('b', 'a4'): 'geo_b_a4', ('a3', 'a4'): 'geo_a3_a4'}
print("used off points:", USED_OFF, "of", len(OFFNAMES))
print("pair targets computed:", len(PAIR_TARGET))

def pointwise_term(p, q):
    s = "Pointwise3.nil"
    for i in reversed(range(8)):
        if p[i] != q[i]:
            proof = "p3_ne Bool.false_ne_true" if p[i] == F else "p3_ne (fun h => Bool.false_ne_true h.symm)"
        else:
            proof = "p3_eq rfl"
        s = f"Pointwise3.cons ({proof}) ({s})"
    return s

S = 5
L = []
L.append("import LeanReceipts.Rung4")
L.append("")
L.append("/-!")
L.append("# RUNG FIVE: the certificate subset vs 5-term DNFs - the dual certificate, proven")
L.append("")
L.append("From run 191's LP certificate: nu* = 6 > 5 - six ON points pairwise non-co-coverable")
L.append("(every subcube covering two contains an OFF point). The Move-2 weight sequence stays")
L.append("integral: 3, 4, 5, 6 - the certificate at rung s is (s+1) mutually OFF-separated ON")
L.append("points. The pigeonhole: 6 points in 5 cubes forces a shared cube; the geometry puts an")
L.append("OFF point inside it; the DNF errs. The tree is generated (6 points, 5 cubes).")
L.append("-/")
L.append("")

# ---------- the fifteen pairwise geometry lemmas ----------
for i in range(len(ONAMES)):
    for j in range(i + 1, len(ONAMES)):
        xi, xj = ONAMES[i], ONAMES[j]
        p, q = ON[xi], ON[xj]
        if (xi, xj) in EXISTING:
            continue
        tgt_name = PAIR_TARGET[(xi, xj)]
        r = OFF[tgt_name]
        nm = f"geo_{xi}_{xj}"
        L.append(f"/-- GEOMETRY (pair {xi} / {xj}): a cube covering both contains {tgt_name}. -/")
        L.append(f"theorem {nm} (c : List Lit)")
        L.append(f"    (h1 : termSat c {bl(p)} = true)")
        L.append(f"    (h2 : termSat c {bl(q)} = true) :")
        L.append(f"    termSat c {bl(r)} = true :=")
        L.append(f"  geo_gen c {bl(p)} {bl(q)} {bl(r)} h1 h2 (by rfl) ({pointwise_term(p, q)})")
        L.append("")

# ---------- the membership facts (the 6 ON + the USED OFF only) ----------
L.append("/-- The certificate-subset membership facts (the points written as in A8's definition). -/")
mem = {}
for nm in ONAMES:
    bits = ON[nm]
    mem[nm] = " :: ".join(("true" if b else "false") for b in bits) + " :: []"
for nm in USED_OFF:
    bits = OFF[nm]
    mem[nm] = " :: ".join(("true" if b else "false") for b in bits) + " :: []"
for nm, form in mem.items():
    L.append(f"theorem a8_{nm}_mem : {form} \u2208 Cert5 := by simp [Cert5]")
L.append("")

# ---------- dnf_split5 ----------
L.append("/-- dnf_split5: a DNF correct on an ON point covers it from one of its five cubes. -/")
L.append("theorem dnf_split5 (p1 p2 p3 p4 p5 : List Lit) (s : List Bool)")
L.append("    (hcorr : Correct5 p1 p2 p3 p4 p5) (hmem : s \u2208 Cert5) (hs : satOfBits s = true) :")
L.append("    termSat p1 s = true \u2228 termSat p2 s = true \u2228 termSat p3 s = true \u2228 termSat p4 s = true \u2228 termSat p5 s = true := by")
L.append("  have hx := hcorr s hmem")
L.append("  rw [hs] at hx")
L.append("  simp only [dnfVal, List.any_cons, List.any_nil] at hx")
# the nested Bool cases, five deep: depth-d true = (d-1) nested Or.inr's then Or.inl rfl
def wraps(d, last):
    s = "(Or.inr rfl)" if last else "(Or.inl rfl)"
    for _ in range((d - 1) if not last else 3):
        s = "Or.inr (" + s + ")"
    return s
for d in range(1, 6):
    ind = "  " * d
    if d < 5:
        L.append(ind + f"cases hb{d} : termSat p{d} s with")
        L.append(ind + f"| true => exact {wraps(d, False)}")
        L.append(ind + "| false =>")
        L.append(ind + f"  simp only [hb{d}, Bool.false_or] at hx")
    else:
        L.append(ind + f"cases hb5 : termSat p5 s with")
        L.append(ind + f"| true => exact {wraps(5, True)}")
        L.append(ind + f"| false => simp [hb5] at hx")

# ---------- the parameterized err lemma ----------
L.append("/-- The err on any OFF point of A8 (the 5-term DNF says true where the label is false). -/")
L.append("theorem err5 (p1 p2 p3 p4 p5 : List Lit) (s : List Bool)")
L.append("    (hs : satOfBits s = false) (hmem : s \u2208 Cert5)")
L.append("    (hcov : dnfVal [p1, p2, p3, p4, p5] s = true)")
L.append("    (hcorr : Correct5 p1 p2 p3 p4 p5) : False := by")
L.append("  have h := hcorr s hmem")
L.append("  rw [hs] at h")
L.append("  simp [hcov] at h")
L.append("")

# ---------- the OFF labels (only the used ones) ----------
L.append("/-- The OFF labels of the certificate subset. -/")
for nm in USED_OFF:
    L.append(f"theorem a8_{nm}_false : satOfBits {bl(OFF[nm])} = false :=")
    L.append(f"  by simp [satOfBits, parseLen, parseLenF, satF, evalF]")
L.append("")

# ---------- the pigeonhole tree: 6 points, 5 cubes ----------
def find_pair(assign):
    for i in range(len(assign)):
        for j in range(i + 1, len(assign)):
            if assign[i] == assign[j]:
                return (i, j)
    return None

def close(pair, assign, ind, out):
    i, j = pair
    c = assign[i]
    xi, xj = ONAMES[i], ONAMES[j]
    tgt = PAIR_TARGET[(xi, xj)]
    geoname = EXISTING.get((xi, xj), f"geo_{xi}_{xj}")
    out.append(ind + f"have geo := {geoname} p{c+1} h{i}{c} h{j}{c}")
    out.append(ind + f"exact err5 p1 p2 p3 p4 p5 {bl(OFF[tgt])} a8_{tgt}_false a8_{tgt}_mem")
    out.append(ind + f"    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr")

def emit_cases(idx, assign, varname, level, ind, out):
    out.append(ind + f"cases {varname} with")
    out.append(ind + f"| inl h{idx}{level} =>")
    node(idx + 1, assign + [level], ind + "  ", out)
    if level < S - 2:
        rest = f"t{idx}{level}"
        out.append(ind + f"| inr {rest} =>")
        emit_cases(idx, assign, rest, level + 1, ind + "  ", out)
    else:
        out.append(ind + f"| inr h{idx}{S-1} =>")
        node(idx + 1, assign + [S - 1], ind + "  ", out)

def cases_block(idx, assign, ind, out):
    emit_cases(idx, assign, f"hon{idx+1}", 0, ind, out)

def node(idx, assign, ind, out):
    pair = find_pair(assign)
    if pair is not None:
        close(pair, assign, ind, out)
        return
    if idx == 6:
        out.append(ind + "exact absurd rfl (by decide)")
        return
    cases_block(idx, assign, ind, out)

L.append("/-- The pigeonhole: 6 certified ON points in 5 cubes - some cube covers two of them,")
L.append("the geometry puts an OFF point inside that cube, the DNF errs on it. Generated. -/")
L.append("theorem rung5_false (p1 p2 p3 p4 p5 : List Lit) (hcorr : Correct5 p1 p2 p3 p4 p5) : False := by")
for k, nm in enumerate(ONAMES):
    L.append(f"  have hon{k+1} := dnf_split5 p1 p2 p3 p4 p5 {bl(ON[nm])} hcorr a8_{nm}_mem")
    L.append("      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])")
node(0, [], "  ", L)
L.append("")
L.append("/-- THE RUNG-FIVE RECEIPT: no 5-term DNF is correct on A8. -/")
L.append("theorem receipt_rung5 : ReceiptRung5 :=")
L.append("  fun p1 p2 p3 p4 p5 _ _ _ _ _ hc => rung5_false p1 p2 p3 p4 p5 hc")
L.append("")

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Rung5.lean').write_text(
    "\n".join(L), encoding='utf-8')
print("Rung5.lean generated:", len(L), "lines")
