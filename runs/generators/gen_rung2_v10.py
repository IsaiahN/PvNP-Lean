from pathlib import Path

F, T = False, True

def bl(bs):
    return "[" + ", ".join("true" if b else "false" for b in bs) + "]"

A  = [F,T,F,F,F,F,F,F]   # a       '01000000'  ON
FL = [F]*8               # FALSE   '00000000'  OFF
NF = [T] + [F]*7         # NOT-FALSE '10000000' ON
O2 = [T,F,T,F,F,F,F,F]   # OFF2    '10100000'  OFF
A2 = [T,F,T,F,F,T,F,F]   # a2      '10100100'  ON

# the geometry asserts: wherever the two covering points agree, the OFF point shares the bit
for (p, q, r) in ((A, NF, FL), (A, A2, FL), (NF, A2, O2)):
    for i in range(8):
        if p[i] == q[i]:
            assert r[i] == p[i], ("geometry violation", p, q, r, i)
print("geometry asserts pass")

L = []
L.append("import LeanReceipts.Statement")
L.append("")
L.append("/-!")
L.append("# RUNG TWO: the 5-point antichecker vs 2-term DNFs - the DUAL certificate, proven")
L.append("")
L.append("The dual certificate: the uniform measure on the 3 ON points (M = 1: every subcube")
L.append("avoiding the OFF points covers at most one ON point; total mass 3 > 2). A 2-term DNF")
L.append("correct on A5 would be a 2-cover of the ON points - covering at most 2. Contradiction.")
L.append("")
L.append("The proof structure: `stepSat` (the per-position fact) + `geo_gen` (the recursion on")
L.append("the tails over the pointwise triple-relation `Pointwise3` - no hypothesis threading,")
L.append("one induction) applied three times to the concrete pairs; then the 8-case pigeonhole:")
L.append("with three ON points in two cubes some cube covers two, the geometry puts an OFF point")
L.append("inside it, the DNF misclassifies the OFF point.")
L.append("-/")
L.append("")
L.append("/-- The pointwise triple-relation: at every position, if the two covering points agree")
L.append("then the OFF point carries that common bit. -/")
L.append("inductive Pointwise3 : List Bool \u2192 List Bool \u2192 List Bool \u2192 Prop")
L.append("  | nil : Pointwise3 [] [] []")
L.append("  | cons {bp bq br : Bool} {p' q' r' : List Bool} :")
L.append("      (bp = bq \u2192 br = bp) \u2192 Pointwise3 p' q' r' \u2192")
L.append("      Pointwise3 (bp :: p') (bq :: q') (br :: r')")

L.append('')
L.append('/-- The two pointwise-proof helpers (term-level, no tactic blocks in the corollaries). -/')
L.append('theorem p3_ne {bp bq br : Bool} (hne : bp \u2260 bq) : bp = bq \u2192 br = bp :=')
L.append('  fun hcon => absurd hcon hne')
L.append('theorem p3_eq {bp br : Bool} (he : br = bp) : bp = bp \u2192 br = bp := fun _ => he')
L.append('')
# ---------- the per-position step ----------
L.append("")
L.append("/-- The per-position fact: a literal satisfied by both p and q is satisfied by r,")
L.append("whenever r carries the common bit at every agreement position. -/")
L.append("theorem stepSat (l : Lit) (bp bq br : Bool)")
L.append("    (h1 : litSat l bp = true) (h2 : litSat l bq = true)")
L.append("    (hgeo : bp = bq \u2192 br = bp) : litSat l br = true := by")
L.append("  cases l with")
L.append("  | any => simp [litSat]")
L.append("  | zero =>")
L.append("    cases bp with")
L.append("    | false =>")
L.append("      cases bq with")
L.append("      | false => have hg := hgeo rfl; simp [litSat, hg]")
L.append("      | true => simp [litSat] at h2")
L.append("    | true => simp [litSat] at h1")
L.append("  | one =>")
L.append("    cases bp with")
L.append("    | false => simp [litSat] at h1")
L.append("    | true =>")
L.append("      cases bq with")
L.append("      | false => simp [litSat] at h2")
L.append("      | true => have hg := hgeo rfl; simp [litSat, hg]")

# ---------- the recursion ----------
L.append("")
L.append("/-- The geometry recursion: a cube covering both p and q covers every r that carries")
L.append("the common bit at each agreement position (with matching lengths). -/")
L.append("theorem geo_gen (c : List Lit) : \u2200 (p q r : List Bool),")
L.append("    termSat c p = true \u2192 termSat c q = true \u2192 p.length = r.length \u2192")
L.append("    Pointwise3 p q r \u2192")
L.append("    termSat c r = true := by")
L.append("  induction c with")
L.append("  | nil =>")
L.append("    intro p q r h1 h2 hL h")
L.append("    cases p with")
L.append("    | cons bp p' => simp [termSat] at h1")
L.append("    | nil =>")
L.append("      cases r with")
L.append("      | cons br r' =>")
L.append("        simp only [List.length_cons, List.length_nil] at hL")
L.append("        omega")
L.append("      | nil => exact h1")
L.append("  | cons l c' ih =>")
L.append("    intro p q r h1 h2 hL h")
L.append("    cases p with")
L.append("    | nil => simp [termSat] at h1")
L.append("    | cons bp p' =>")
L.append("      cases q with")
L.append("      | nil => simp [termSat] at h2")
L.append("      | cons bq q' =>")
L.append("        cases r with")
L.append("        | nil =>")
L.append("          simp only [List.length_cons, List.length_nil] at hL")
L.append("          omega")
L.append("        | cons br r' =>")
L.append("          simp only [termSat, Bool.and_eq_true] at h1 h2 \u22a2")
L.append("          cases h with")
L.append("          | cons hg ht =>")
L.append("            have hlen : p'.length = r'.length := by")
L.append("              have h2' : p'.length + 1 = r'.length + 1 := hL")
L.append("              omega")
L.append("            exact \u27e8stepSat l bp bq br h1.1 h2.1 hg, ih p' q' r' h1.2 h2.2 hlen ht\u27e9")

# ---------- the three geometry corollaries ----------
def pointwise_term(p, q, r):
    s = "Pointwise3.nil"
    for i in reversed(range(8)):
        if p[i] != q[i]:
            proof = "by intro hcon; simp at hcon"
        else:
            proof = "by intro _; rfl"
        s = f"Pointwise3.cons ({proof}) ({s})"
    return s

def geo_app(name, p, q, r, doc):
    L.append("")
    L.append("/-- " + doc + " -/")
    L.append(f"theorem {name} (c : List Lit)")
    L.append(f"    (h1 : termSat c {bl(p)} = true)")
    L.append(f"    (h2 : termSat c {bl(q)} = true) :")
    L.append(f"    termSat c {bl(r)} = true :=")
    L.append(f"  geo_gen c {bl(p)} {bl(q)} {bl(r)} h1 h2 (by rfl) ({pointwise_term(p, q, r)})")

geo_app("geo_a_nf", A, NF, FL,
        "GEOMETRY (pair a / NOT-FALSE): a cube covering both contains FALSE.")
geo_app("geo_a_a2", A, A2, FL,
        "GEOMETRY (pair a / a2): a cube covering both contains FALSE.")
geo_app("geo_nf_a2", NF, A2, O2,
        "GEOMETRY (pair NOT-FALSE / a2): a cube covering both contains OFF2.")

# ---------- the A5 membership facts ----------
L.append("")
L.append("/-- The five A5 membership facts (the points written as in A5's definition). -/")
L.append("theorem a5_a_mem : false :: true :: List.replicate 6 false \u2208 A5 := by simp [A5]")
L.append("theorem a5_false_mem : List.replicate 8 false \u2208 A5 := by simp [A5]")
L.append("theorem a5_nf_mem : true :: List.replicate 7 false \u2208 A5 := by simp [A5]")
L.append("theorem a5_off2_mem : true :: false :: true :: List.replicate 5 false \u2208 A5 := by simp [A5]")
L.append("theorem a5_a2_mem : true :: false :: true :: false :: false :: true :: List.replicate 2 false \u2208 A5 := by simp [A5]")

# ---------- dnf_split ----------
L.append("")
L.append("/-- dnf_split: a DNF correct on an ON point covers it from one of its two cubes. -/")
L.append("theorem dnf_split (p1 p2 : List Lit) (s : List Bool)")
L.append("    (hcorr : Correct2 p1 p2) (hmem : s \u2208 A5) (hs : satOfBits s = true) :")
L.append("    termSat p1 s = true \u2228 termSat p2 s = true := by")
L.append("  have hx := hcorr s hmem")
L.append("  rw [hs] at hx")
L.append("  simp only [dnfVal, List.any_cons, List.any_nil] at hx")
L.append("  cases hb : termSat p1 s with")
L.append("  | true => exact Or.inl rfl")
L.append("  | false =>")
L.append("    simp only [hb, Bool.false_or] at hx")
L.append("    cases hb2 : termSat p2 s with")
L.append("    | true => exact Or.inr rfl")
L.append("    | false => simp [hb2] at hx")

# ---------- the err lemmas ----------
L.append("")
L.append("/-- The err on the FALSE point: the DNF says true where the label is false. -/")
L.append("theorem false_err (p1 p2 : List Lit)")
L.append("    (hcov : dnfVal [p1, p2] [false, false, false, false, false, false, false, false] = true)")
L.append("    (hcorr : Correct2 p1 p2) : False := by")
L.append("  have h := hcorr [false, false, false, false, false, false, false, false] a5_false_mem")
L.append("  simp [hcov, satOfBits, parseLen, parseLenF, satF, evalF] at h")
L.append("")
L.append("/-- The err on the OFF2 point. -/")
L.append("theorem off2_err (p1 p2 : List Lit)")
L.append("    (hcov : dnfVal [p1, p2] [true, false, true, false, false, false, false, false] = true)")
L.append("    (hcorr : Correct2 p1 p2) : False := by")
L.append("  have h := hcorr [true, false, true, false, false, false, false, false] a5_off2_mem")
L.append("  simp [hcov, satOfBits, parseLen, parseLenF, satF, evalF] at h")

# ---------- the 8-case pigeonhole ----------
L.append("")
L.append("/-- The 8-case pigeonhole: three ON points in two cubes - some cube covers two of them,")
L.append("the geometry puts an OFF point inside that cube, the DNF misclassifies the OFF point. -/")
L.append("theorem rung2_false (p1 p2 : List Lit) (hcorr : Correct2 p1 p2) : False := by")
L.append("  have hon1 := dnf_split p1 p2 [false, true, false, false, false, false, false, false] hcorr a5_a_mem")
L.append("      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])")
L.append("  have hon2 := dnf_split p1 p2 [true, false, false, false, false, false, false, false] hcorr a5_nf_mem")
L.append("      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])")
L.append("  have hon3 := dnf_split p1 p2 [true, false, true, false, false, true, false, false] hcorr a5_a2_mem")
L.append("      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])")
L.append("  cases hon1 with")
L.append("  | inl h11 =>")
L.append("    cases hon2 with")
L.append("    | inl h12 =>")
L.append("      have geo := geo_a_nf p1 h11 h12")
L.append("      exact false_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr")
L.append("    | inr h12 =>")
L.append("      cases hon3 with")
L.append("      | inl h13 =>")
L.append("        have geo := geo_a_a2 p1 h11 h13")
L.append("        exact false_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr")
L.append("      | inr h13 =>")
L.append("        have geo := geo_nf_a2 p2 h12 h13")
L.append("        exact off2_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr")
L.append("  | inr h11 =>")
L.append("    cases hon2 with")
L.append("    | inl h12 =>")
L.append("      cases hon3 with")
L.append("      | inl h13 =>")
L.append("        have geo := geo_nf_a2 p1 h12 h13")
L.append("        exact off2_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr")
L.append("      | inr h13 =>")
L.append("        have geo := geo_a_a2 p2 h11 h13")
L.append("        exact false_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr")
L.append("    | inr h12 =>")
L.append("      have geo := geo_a_nf p2 h11 h12")
L.append("      exact false_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr")
L.append("")
L.append("/-- THE RUNG-TWO RECEIPT: no 2-term DNF is correct on A5. -/")
L.append("theorem receipt_rung2 : ReceiptRung2 := fun p1 p2 _ _ hc => rung2_false p1 p2 hc")
L.append("")

Path(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\Rung2.lean').write_text(
    "\n".join(L), encoding='utf-8')
print("Rung2.lean generated:", len(L), "lines")
