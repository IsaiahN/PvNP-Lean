from pathlib import Path

F, T = False, True

def bl(bs):
    return "[" + ", ".join("true" if b else "false" for b in bs) + "]"

A  = [F,T,F,F,F,F,F,F]   # a       '01000000'  ON
FL = [F]*8               # FALSE   '00000000'  OFF
NF = [T] + [F]*7         # NOT-FALSE '10000000' ON
O2 = [T,F,T,F,F,F,F,F]   # OFF2    '10100000'  OFF
A2 = [T,F,T,F,F,T,F,F]   # a2      '10100100'  ON
A3 = [T,F,T,F,T,F,F,F]   # a3      '10101000'  ON (the rung-three addition)

# the three NEW pairs (the three rung-two pairs are proven in Rung2.lean)
NEWPAIRS = [("geo_a_a3", A, A3, FL,  "GEOMETRY (pair a / a3): a cube covering both contains FALSE."),
            ("geo_nf_a3", NF, A3, O2, "GEOMETRY (pair NOT-FALSE / a3): a cube covering both contains OFF2."),
            ("geo_a2_a3", A2, A3, O2, "GEOMETRY (pair a2 / a3): a cube covering both contains OFF2.")]

# the geometry asserts for the new pairs
for (_nm, p, q, r, _d) in NEWPAIRS:
    for i in range(8):
        if p[i] == q[i]:
            assert r[i] == p[i], ("geometry violation", p, q, r, i)
print("new-pair geometry asserts pass")

# the full pair table for the pigeonhole: pair-key -> (geo name, target)
PAIRINFO = {}
for (nm, p, q, r, _d) in NEWPAIRS:
    PAIRINFO[("a", nm.split("_")[1][1:] if False else "")] = None  # placeholder, filled below
PAIRNAME = {("a","nf"): "geo_a_nf", ("a","a2"): "geo_a_a2", ("nf","a2"): "geo_nf_a2",
            ("a","a3"): "geo_a_a3", ("nf","a3"): "geo_nf_a3", ("a2","a3"): "geo_a2_a3"}
PAIRTGT  = {("a","nf"): FL, ("a","a2"): FL, ("a","a3"): FL,
            ("nf","a2"): O2, ("nf","a3"): O2, ("a2","a3"): O2}
PNAME = ["a", "nf", "a2", "a3"]
PBITS = {"a": A, "nf": NF, "a2": A2, "a3": A3}
# the geometry asserts for ALL six pairs (the rung-two pairs re-verified here)
for i in range(4):
    for j in range(i+1, 4):
        p, q, r = PBITS[PNAME[i]], PBITS[PNAME[j]], PAIRTGT[(PNAME[i], PNAME[j])]
        for k in range(8):
            if p[k] == q[k]:
                assert r[k] == p[k], ("geometry", PNAME[i], PNAME[j], k)
print("all-pair geometry asserts pass")

L = []
L.append("import LeanReceipts.Rung2")
L.append("")
L.append("/-!")
L.append("# RUNG THREE: the 6-point antichecker A6 vs 3-term DNFs - the dual certificate, proven")
L.append("")
L.append("A6 = A5 plus a3 = '10101000' (the record's run-189 extraction: the deterministic")
L.append("restart-0 greedy at s=3; the previous step's 5-point set still admitted the 3-cover")
L.append("['01******', '100*****', '101001**'] - the a3 point breaks it). The dual certificate:")
L.append("the uniform measure on the 4 ON points, M = 1 (every subcube avoiding the two OFF")
L.append("points covers at most one ON point - the complete 6,113-admissible-cube scan), the")
L.append("total mass 4 > 3 - no 3-cover by weak duality.")
L.append("")
L.append("The proof reuses rung two's machinery verbatim: geo_gen (Rung2.lean) gives the three")
L.append("NEW pairwise geometry lemmas (the three rung-two pairs are imported); dnf_split3 is")
L.append("dnf_split's three-cube form; the pigeonhole: 4 ON points in 3 cubes - some cube covers")
L.append("two of them, the geometry puts an OFF point inside it, the DNF misclassifies it.")
L.append("-/")
L.append("")

# ---------- the three new geometry corollaries ----------
def pointwise_term(p, q, r):
    s = "Pointwise3.nil"
    for i in reversed(range(8)):
        if p[i] != q[i]:
            proof = "p3_ne Bool.false_ne_true" if p[i] == F else "p3_ne (fun h => Bool.false_ne_true h.symm)"
        else:
            proof = "p3_eq rfl"
        s = f"Pointwise3.cons ({proof}) ({s})"
    return s

for (nm, p, q, r, doc) in NEWPAIRS:
    L.append("/-- " + doc + " -/")
    L.append(f"theorem {nm} (c : List Lit)")
    L.append(f"    (h1 : termSat c {bl(p)} = true)")
    L.append(f"    (h2 : termSat c {bl(q)} = true) :")
    L.append(f"    termSat c {bl(r)} = true :=")
    L.append(f"  geo_gen c {bl(p)} {bl(q)} {bl(r)} h1 h2 (by rfl) ({pointwise_term(p, q, r)})")
    L.append("")

# ---------- the A6 membership facts ----------
L.append("/-- The six A6 membership facts (the points written as in A6's definition). -/")
L.append("theorem a6_a_mem : false :: true :: List.replicate 6 false \u2208 A6 := by simp [A6]")
L.append("theorem a6_false_mem : List.replicate 8 false \u2208 A6 := by simp [A6]")
L.append("theorem a6_nf_mem : true :: List.replicate 7 false \u2208 A6 := by simp [A6]")
L.append("theorem a6_off2_mem : true :: false :: true :: List.replicate 5 false \u2208 A6 := by simp [A6]")
L.append("theorem a6_a2_mem : true :: false :: true :: false :: false :: true :: List.replicate 2 false \u2208 A6 := by simp [A6]")
L.append("theorem a6_a3_mem : true :: false :: true :: false :: true :: List.replicate 3 false \u2208 A6 := by simp [A6]")
L.append("")

# ---------- dnf_split3 ----------
L.append("/-- dnf_split3: a DNF correct on an ON point covers it from one of its three cubes. -/")
L.append("theorem dnf_split3 (p1 p2 p3 : List Lit) (s : List Bool)")
L.append("    (hcorr : Correct3 p1 p2 p3) (hmem : s \u2208 A6) (hs : satOfBits s = true) :")
L.append("    termSat p1 s = true \u2228 termSat p2 s = true \u2228 termSat p3 s = true := by")
L.append("  have hx := hcorr s hmem")
L.append("  rw [hs] at hx")
L.append("  simp only [dnfVal, List.any_cons, List.any_nil] at hx")
L.append("  cases hb1 : termSat p1 s with")
L.append("  | true => exact Or.inl rfl")
L.append("  | false =>")
L.append("    simp only [hb1, Bool.false_or] at hx")
L.append("    cases hb2 : termSat p2 s with")
L.append("    | true => exact Or.inr (Or.inl rfl)")
L.append("    | false =>")
L.append("      simp only [hb2, Bool.false_or] at hx")
L.append("      cases hb3 : termSat p3 s with")
L.append("      | true => exact Or.inr (Or.inr rfl)")
L.append("      | false => simp [hb3] at hx")
L.append("")

# ---------- the err lemmas (the 3-term DNF) ----------
L.append("/-- The err on the FALSE point (the 3-term DNF). -/")
L.append("theorem false3_err (p1 p2 p3 : List Lit)")
L.append("    (hcov : dnfVal [p1, p2, p3] [false, false, false, false, false, false, false, false] = true)")
L.append("    (hcorr : Correct3 p1 p2 p3) : False := by")
L.append("  have h := hcorr [false, false, false, false, false, false, false, false] a6_false_mem")
L.append("  simp [hcov, satOfBits, parseLen, parseLenF, satF, evalF] at h")
L.append("")
L.append("/-- The err on the OFF2 point (the 3-term DNF). -/")
L.append("theorem off23_err (p1 p2 p3 : List Lit)")
L.append("    (hcov : dnfVal [p1, p2, p3] [true, false, true, false, false, false, false, false] = true)")
L.append("    (hcorr : Correct3 p1 p2 p3) : False := by")
L.append("  have h := hcorr [true, false, true, false, false, false, false, false] a6_off2_mem")
L.append("  simp [hcov, satOfBits, parseLen, parseLenF, satF, evalF] at h")
L.append("")

# ---------- the pigeonhole tree: 4 ON points, 3 cubes ----------
def find_pair(assign):
    for i in range(len(assign)):
        for j in range(i + 1, len(assign)):
            if assign[i] == assign[j]:
                return (i, j)
    return None

def close(pair, assign, ind, out):
    i, j = pair
    c = assign[i]
    pi, pj = PNAME[i], PNAME[j]
    key = (pi, pj)
    tgt = PAIRTGT[key]
    geoname = PAIRNAME[key]
    out.append(ind + f"have geo := {geoname} p{c+1} h{i}{c} h{j}{c}")
    errname = "false3_err" if tgt is FL else "off23_err"
    out.append(ind + f"exact {errname} p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr")

def cases_block(idx, assign, ind, out):
    pt = idx  # the point being assigned
    out.append(ind + f"cases hon{pt+1} with")
    out.append(ind + "| inl h%d0 =>" % pt)
    node(idx + 1, assign + [0], ind + "  ", out)
    out.append(ind + "| inr r%d =>" % pt)
    out.append(ind + "  cases r%d with" % pt)
    out.append(ind + "  | inl h%d1 =>" % pt)
    node(idx + 1, assign + [1], ind + "    ", out)
    out.append(ind + "  | inr h%d2 =>" % pt)
    node(idx + 1, assign + [2], ind + "    ", out)

def node(idx, assign, ind, out):
    pair = find_pair(assign)
    if pair is not None:
        close(pair, assign, ind, out)
        return
    if idx == 4:
        # unreachable by pigeonhole; kept honest - nothing to prove here
        out.append(ind + "exact absurd rfl (by decide)")
        return
    cases_block(idx, assign, ind, out)

L.append("/-- The pigeonhole: 4 ON points in 3 cubes - some cube covers two of them; the")
L.append("geometry puts an OFF point inside that cube; the DNF misclassifies the OFF point.")
L.append("The case tree is generated (every assignment of the four points to the three cubes")
L.append("hits a shared cube before the fourth assignment completes). -/")
L.append("theorem rung3_false (p1 p2 p3 : List Lit) (hcorr : Correct3 p1 p2 p3) : False := by")
L.append("  have hon1 := dnf_split3 p1 p2 p3 [false, true, false, false, false, false, false, false] hcorr a6_a_mem")
L.append("      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])")
L.append("  have hon2 := dnf_split3 p1 p2 p3 [true, false, false, false, false, false, false, false] hcorr a6_nf_mem")
L.append("      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])")
L.append("  have hon3 := dnf_split3 p1 p2 p3 [true, false, true, false, false, true, false, false] hcorr a6_a2_mem")
L.append("      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])")
L.append("  have hon4 := dnf_split3 p1 p2 p3 [true, false, true, false, true, false, false, false] hcorr a6_a3_mem")
L.append("      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])")
node(0, [], "  ", L)
L.append("")
L.append("/-- THE RUNG-THREE RECEIPT: no 3-term DNF is correct on A6. -/")
L.append("theorem receipt_rung3 : ReceiptRung3 := fun p1 p2 p3 _ _ _ hc => rung3_false p1 p2 p3 hc")
L.append("")

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Rung3.lean').write_text(
    "\n".join(L), encoding='utf-8')
print("Rung3.lean generated:", len(L), "lines")
