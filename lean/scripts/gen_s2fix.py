import re, os

src = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeQ_s2.lean"
dst = r"C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\ProbeQ_s2_fixed.lean"
t = open(src, encoding="utf-8").read()

# ---------- 1. THE DUPLICATE REMOVAL ----------
DUPS = ["restSigOk6s2_true", "headSigOk6_true", "F6s2_len", "F6s2_nodup",
        "F6s2_valid", "F6s2_err_true", "F6s2_sound_true", "resist6s2_l1_true"]
removed = 0
for name in DUPS:
    t, n = re.subn(rf"^theorem {name} : .*= true := by decide\s*$",
                   f"-- [s2fix] `{name}` supplied by the B5QFix* imports", t, flags=re.M)
    removed += n
    if n == 0:
        t, n = re.subn(rf"^theorem {name} : \(F6s2idx\.all[\s\S]*?\)\) = true := by decide\s*$",
                       f"-- [s2fix] `{name}` supplied by the B5QFix* imports", t, flags=re.M)
        removed += n
print("duplicates removed:", removed)

# ---------- 2. THE IMPORTS ----------
t = t.replace("import LeanReceipts.Mathlib.Tactic",
              "import LeanReceipts.B5QDataDefsAll\n"
              "import LeanReceipts.B5QFixRestSig\nimport LeanReceipts.B5QFixF6s2Err\n"
              "import LeanReceipts.B5QFixF6s2Snd\nimport LeanReceipts.B5QFixF6s3Err\n"
              "import LeanReceipts.B5QFixF6s3Snd\nimport LeanReceipts.B5QFixF6s3Val\n"
              "import LeanReceipts.Mathlib.Tactic")

# ---------- 3. THE RANGE+GETD REWRITES (no idxZip in the decided terms) ----------
t = t.replace(
    "def census6_fundist : Bool := (idxZip G0 censusClass6).all (fun e =>\n"
    "  (idxZip G0 censusClass6).all (fun f =>\n"
    "    e.1 == f.1 || !(agreeInputs6 (atG censusClass6 e.1) (atG censusClass6 f.1))))",
    "def census6_fundist : Bool := (List.range censusClass6.length).all (fun j =>\n"
    "  (idxZip G0 censusClass6).all (fun f =>\n"
    "    j == f.1 || !(agreeInputs6 (atG censusClass6 j) (atG censusClass6 f.1))))")
t = t.replace(
    "def census8_fundist : Bool := (idxZip G0 censusClass8).all (fun e =>\n"
    "  (idxZip G0 censusClass8).all (fun f =>\n"
    "    e.1 == f.1 || decide (f.1 <= e.1) ||\n"
    "      !(agreeInputs8 (atG censusClass8 e.1) (atG censusClass8 f.1))))",
    "def census8_fundist : Bool := (List.range censusClass8.length).all (fun j =>\n"
    "  (idxZip G0 censusClass8).all (fun f =>\n"
    "    j == f.1 || decide (f.1 <= j) ||\n"
    "      !(agreeInputs8 (atG censusClass8 j) (atG censusClass8 f.1))))")
t = t.replace(
    "def census6_complete : Bool := (idxZip (([], []) : List Nat \u00d7 List Bool) syntDom6).all (fun e =>\n"
    "  (B5J.inputsList 6).all (fun a =>\n"
    "    rawEval e.2.1 e.2.2 a == midEvalR (atG censusClass6 (syntMatch6.getD e.1 0)) a))",
    "def census6_complete : Bool := (List.range syntDom6.length).all (fun j =>\n"
    "  (B5J.inputsList 6).all (fun a =>\n"
    "    rawEval (syntDom6.getD j default).1 (syntDom6.getD j default).2 a == "
    "midEvalR (atG censusClass6 (syntMatch6.getD j 0)) a))")
t = t.replace(
    "def census8_complete : Bool := (idxZip (([], []) : List Nat \u00d7 List Bool) syntDom8).all (fun e =>\n"
    "  (B5J.inputsList 8).all (fun a =>\n"
    "    rawEval e.2.1 e.2.2 a == midEvalR (atG censusClass8 (syntMatch8.getD e.1 0)) a))",
    "def census8_complete : Bool := (List.range syntDom8.length).all (fun j =>\n"
    "  (B5J.inputsList 8).all (fun a =>\n"
    "    rawEval (syntDom8.getD j default).1 (syntDom8.getD j default).2 a == "
    "midEvalR (atG censusClass8 (syntMatch8.getD j 0)) a))")

# ---------- 4. THE INTERVAL CHAINS (the getD_forall_split pattern, proven) ----------
def emit_chain(name, def_name, total_expr, Q, c):
    """The chunk decides over the outer range + the getD_forall_split chain +
    the final via the def unfold. Q = the outer predicate (fun j => ...)."""
    out = []
    out.append(f"\n/- THE OUTER-LOOP INTERVAL CHAIN FOR {name} (chunks of {c}). -/\n")
    out.append(f"\ntheorem {name}_chain_base : (List.range 0).all (fun j => {Q} j) = true := rfl\n")
    prev = f"{name}_chain_base"
    # the total is an expression — the chunk count needs the literal: the caller passes it
    return out, prev

CH = [("census6_fundist", "censusClass6.length", 20, 164),
      ("census8_fundist", "censusClass8.length", 20, 298),
      ("census6_complete", "syntDom6.length", 20, 300),
      ("census8_complete", "syntDom8.length", 20, 500)]

mach = """
/- ============================================================
THE S2 FIX (the main session): the duplicates removed (supplied by
the B5QFix* imports); the fundist/complete rewrites in the range+getD
form (no idxZip construction in the decided terms) and CHUNKED over
the outer loops (the getD_forall_split interval machinery, proven).
============================================================ -/

theorem idxZip_all_from_forall {A : Type} (Q : Nat -> A -> Bool) (d : A) (l : List A)
    (h : forall i : Nat, i < l.length -> Q i ((idxFrom d 0 l).getD i (0, d)) = true) :
    (idxZip d l).all Q = true := by
  rw [all_from_getD_forall Q (0, d) (idxZip d l)]
  intro i hi
  have hget : (idxZip d l).getD i (0, d) = (i, l.getD i d) := by
    have hz : idxZip d l = idxFrom d 0 l := by
      apply List.ext_getElem <;> simp [idxZip, idxFrom] <;> omega
    rw [hz, idxFrom_getD d]
    simp [hi]
  rw [hget]
  exact h i (by rw [List.length_idxFrom]; exact hi)
"""
out = [t, mach]

for name, len_expr, c, total_lit in CH:
    Q = f"{name}_Qj"
    # the outer predicate as a named def (the getD-based form)
    if name == "census6_fundist":
        qdef = (f"def {Q} (j : Nat) : Bool := (idxZip G0 censusClass6).all (fun f =>\n"
                f"    j == f.1 || !(agreeInputs6 (atG censusClass6 j) (atG censusClass6 f.1)))")
        final_link = f"  rfl"
    elif name == "census8_fundist":
        qdef = (f"def {Q} (j : Nat) : Bool := (idxZip G0 censusClass8).all (fun f =>\n"
                f"    j == f.1 || decide (f.1 <= j) ||\n"
                f"      !(agreeInputs8 (atG censusClass8 j) (atG censusClass8 f.1)))")
        final_link = f"  rfl"
    elif name == "census6_complete":
        qdef = (f"def {Q} (j : Nat) : Bool := (B5J.inputsList 6).all (fun a =>\n"
                f"    rawEval (syntDom6.getD j default).1 (syntDom6.getD j default).2 a == "
                f"midEvalR (atG censusClass6 (syntMatch6.getD j 0)) a)")
        final_link = f"  rfl"
    else:
        qdef = (f"def {Q} (j : Nat) : Bool := (B5J.inputsList 8).all (fun a =>\n"
                f"    rawEval (syntDom8.getD j default).1 (syntDom8.getD j default).2 a == "
                f"midEvalR (atG censusClass8 (syntMatch8.getD j 0)) a)")
        final_link = f"  rfl"
    out.append("\n" + qdef + "\n")
    # the chunk decides + the chain
    out.append(f"\ntheorem {name}_chain_base : (List.range 0).all (fun j => {Q} j) = true := rfl\n")
    prev = f"{name}_chain_base"
    for a in range(0, total_lit, c):
        ci = min(c, total_lit - a)
        thm = f"{name}_chunk_{a}"
        # the chunk decide: (range ci).all (fun j => Qj (a + j)) — the Q's arg is the GLOBAL j:
        # the getD_forall_split's form: (range (n - a)).all (fun t => P (a + t)) — the chunk:
        out.append(f"\ntheorem {thm} : (List.range {ci}).all (fun t => {Q} ({a} + t)) = true := by decide\n")
        out.append(f"\ntheorem {name}_step_{a} : forall j : Nat, {a} <= j -> j < {a + ci} -> {Q} j = true := by\n"
                   f"  exact forall_of_range_chunk {Q} default (List.range {len_expr}) {a} {ci} {thm}\n")
        out.append(f"\ntheorem {name}_chain_{a} : forall j : Nat, j < {len_expr} -> {Q} j = true := by\n"
                   f"  exact getD_forall_split {Q} default (List.range {len_expr}) {len_expr} {a} {ci} (by omega) {name}_step_{a} {prev}\n")
        prev = f"{name}_chain_{a}"
    # the final: the def unfolds to (range len).all Qj = the chain's form
    out.append(f"\ntheorem {name}_true : {name} = true := by\n"
               f"  rw [{name}]\n"
               f"  exact {prev}\n")

open(dst, "w", encoding="utf-8").write("\n".join(out))
print("written (s2fix complete: the duplicates + the imports + the rewrites + the interval chains)")
